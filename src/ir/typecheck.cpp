#include "telos/typecheck.hpp"

#include "telos/borrow_check.hpp"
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

constexpr bool is_int_arith(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64 ||
           k == TypeKind::U32 || k == TypeKind::U64;
}

constexpr bool is_float_type(TypeKind k) noexcept {
    return k == TypeKind::F32 || k == TypeKind::F64;
}

constexpr bool is_numeric_arith(TypeKind k) noexcept {
    return is_int_arith(k) || is_float_type(k);
}

constexpr bool is_castable_scalar(TypeKind k) noexcept {
    return k == TypeKind::Bool || k == TypeKind::U8 || is_numeric_arith(k);
}

constexpr bool is_eq_scalar(TypeKind k) noexcept {
    return k == TypeKind::Bool || k == TypeKind::U8 || is_numeric_arith(k);
}

constexpr bool is_atomic_elem(TypeKind k) noexcept {
    return k == TypeKind::Bool || k == TypeKind::I32 || k == TypeKind::I64 ||
           k == TypeKind::U32 || k == TypeKind::U64;
}

constexpr bool is_borrow_kind(TypeKind k) noexcept {
    return k == TypeKind::Ref || k == TypeKind::MutRef || k == TypeKind::MutSlice;
}

constexpr bool is_valid_cas_order(MemoryOrder succ, MemoryOrder fail) noexcept {
    if (fail == MemoryOrder::Release || fail == MemoryOrder::AcqRel) {
        return false;
    }
    if (fail == MemoryOrder::SeqCst && succ != MemoryOrder::SeqCst) {
        return false;
    }
    if (fail == MemoryOrder::Acquire &&
        (succ == MemoryOrder::Relaxed || succ == MemoryOrder::Release)) {
        return false;
    }
    return true;
}

bool is_const_global_init_expr(const Expr& expr, uint32_t depth = 0) noexcept {
    if (depth > kMaxIrDepth) {
        return false;
    }
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool> ||
                          std::is_same_v<T, Expr::LitI32> ||
                          std::is_same_v<T, Expr::LitI64> ||
                          std::is_same_v<T, Expr::LitU32> ||
                          std::is_same_v<T, Expr::LitU64> ||
                          std::is_same_v<T, Expr::LitF32> ||
                          std::is_same_v<T, Expr::LitF64> ||
                          std::is_same_v<T, Expr::LitStrZ> ||
                          std::is_same_v<T, Expr::CondVarNew> ||
                          std::is_same_v<T, Expr::FnPtrNull> ||
                          std::is_same_v<T, Expr::FnAddr>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand && is_const_global_init_expr(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return node.lhs && node.rhs &&
                       is_const_global_init_expr(*node.lhs, depth + 1) &&
                       is_const_global_init_expr(*node.rhs, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                return node.operand && is_const_global_init_expr(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    if (!is_const_global_init_expr(fv, depth + 1)) return false;
                }
                return true;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return !node.payload || is_const_global_init_expr(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                return node.value && is_const_global_init_expr(*node.value, depth + 1);
            } else {
                return false;
            }
        },
        expr.node);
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
    if (const auto* lock_s = std::get_if<Stmt::WithLock>(&stmt.node)) {
        return block_definitely_returns(lock_s->body, depth + 1);
    }
    if (const auto* rlock_s = std::get_if<Stmt::WithReadLock>(&stmt.node)) {
        return block_definitely_returns(rlock_s->body, depth + 1);
    }
    if (const auto* wlock_s = std::get_if<Stmt::WithWriteLock>(&stmt.node)) {
        return block_definitely_returns(wlock_s->body, depth + 1);
    }
    // Stmt::While may execute 0 times, so it conservatively does not definitely return.
    return false;
}

bool is_test_literal(const Expr& expr) noexcept {
    if (std::holds_alternative<Expr::LitBool>(expr.node) ||
        std::holds_alternative<Expr::LitI32>(expr.node) ||
        std::holds_alternative<Expr::LitI64>(expr.node) ||
        std::holds_alternative<Expr::LitU32>(expr.node) ||
        std::holds_alternative<Expr::LitU64>(expr.node) ||
        std::holds_alternative<Expr::LitF32>(expr.node) ||
        std::holds_alternative<Expr::LitF64>(expr.node) ||
        std::holds_alternative<Expr::LitStrZ>(expr.node)) {
        return true;
    }
    if (const auto* unary = std::get_if<Expr::Unary>(&expr.node)) {
        if (unary->op == UnaryOp::Neg && unary->operand != nullptr) {
            return std::holds_alternative<Expr::LitI32>(unary->operand->node) ||
                   std::holds_alternative<Expr::LitI64>(unary->operand->node) ||
                   std::holds_alternative<Expr::LitF32>(unary->operand->node) ||
                   std::holds_alternative<Expr::LitF64>(unary->operand->node);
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
    Visibility visibility = Visibility::Public;
    bool is_imported = false;
};

class TypeCheckerImpl {
public:
    TypeCheckerImpl(const TelosModule& mod, const ImportedSymbolTable* imports)
        : mod_(mod), imports_(imports) {}

    TypeCheckResult run() {
        validate_module_and_build_symbols();
        check_struct_invariants();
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
                "subset of [alloc, ffi, io, lock, read_mem, thread, write_mem]",
                format_hex(unknown)));
        }
    }

    TelosType canonicalize_local_type(const TelosType& t, uint32_t depth = 0) const {
        if (depth > kMaxTypeDepth) {
            return t;
        }
        TelosType out = t;
        if (out.kind == TypeKind::Struct) {
            if (const auto it = direct_structs_.find(out.name); it != direct_structs_.end()) {
                out.name = it->second;
            }
        } else if (out.kind == TypeKind::Enum) {
            if (const auto it = direct_enums_.find(out.name); it != direct_enums_.end()) {
                out.name = it->second;
            }
        }
        if (out.elem) {
            out.elem = std::make_unique<TelosType>(canonicalize_local_type(*out.elem, depth + 1));
        }
        if (out.err_type) {
            out.err_type =
                std::make_unique<TelosType>(canonicalize_local_type(*out.err_type, depth + 1));
        }
        for (auto& fp : out.fn_params) {
            fp = canonicalize_local_type(fp, depth + 1);
        }
        return out;
    }

    static bool types_assignable(const TelosType& actual, const TelosType& expected) {
        if (actual == expected) return true;
        if (actual.kind == TypeKind::FnPtr && expected.kind == TypeKind::FnPtr) {
            if (actual.fn_params != expected.fn_params) return false;
            const bool ret_eq = (!actual.elem && !expected.elem) ||
                                (actual.elem && expected.elem && *actual.elem == *expected.elem);
            if (!ret_eq) return false;
            return (actual.fn_effects & ~expected.fn_effects) == 0;
        }
        return false;
    }

    std::vector<ParamDecl> canonicalize_local_params(const std::vector<ParamDecl>& params) const {
        std::vector<ParamDecl> out;
        out.reserve(params.size());
        for (const auto& p : params) {
            out.push_back(ParamDecl{p.name, canonicalize_local_type(p.type), p.secret});
        }
        return out;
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
            case TypeKind::U32:
            case TypeKind::U64:
            case TypeKind::F32:
            case TypeKind::F64:
            case TypeKind::StrZ:
            case TypeKind::Arena:
            case TypeKind::CondVar:
                return true;
            case TypeKind::Struct:
                return !t.name.empty() && direct_structs_.contains(t.name);
            case TypeKind::Enum:
                return !t.name.empty() && direct_enums_.contains(t.name);
            case TypeKind::Handle:
                return !t.name.empty() && is_valid_identifier(t.name);
            case TypeKind::Result:
                return t.elem && t.err_type &&
                       is_type_well_formed(*t.elem, false, depth + 1) &&
                       is_type_well_formed(*t.err_type, false, depth + 1);
            case TypeKind::Slice:
            case TypeKind::MutSlice:
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::StackBuf:
            case TypeKind::Mutex:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Vec:
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
                return t.elem && is_type_well_formed(*t.elem, false, depth + 1);
            case TypeKind::FnPtr: {
                if (!t.elem || !is_type_well_formed(*t.elem, /*allow_void=*/true, depth + 1)) {
                    return false;
                }
                for (const auto& pt : t.fn_params) {
                    if (!is_type_well_formed(pt, false, depth + 1)) return false;
                }
                return true;
            }
            case TypeKind::Atomic:
                return t.elem && is_atomic_elem(t.elem->kind);
            case TypeKind::ThreadHandle:
                return t.elem && is_type_well_formed(*t.elem, /*allow_void=*/true, depth + 1);
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                return false;
        }
        return false;
    }

    bool is_canonical_type_well_formed(const TelosType& t,
                                       bool allow_void,
                                       uint32_t depth = 0) const {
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
            case TypeKind::U32:
            case TypeKind::U64:
            case TypeKind::F32:
            case TypeKind::F64:
            case TypeKind::StrZ:
            case TypeKind::Arena:
            case TypeKind::CondVar:
                return true;
            case TypeKind::Struct:
                return !t.name.empty() && canonical_structs_.contains(t.name);
            case TypeKind::Enum:
                return !t.name.empty() && canonical_enums_.contains(t.name);
            case TypeKind::Handle:
                return !t.name.empty() && is_valid_identifier(t.name);
            case TypeKind::Result:
                return t.elem && t.err_type &&
                       is_canonical_type_well_formed(*t.elem, false, depth + 1) &&
                       is_canonical_type_well_formed(*t.err_type, false, depth + 1);
            case TypeKind::Slice:
            case TypeKind::MutSlice:
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::StackBuf:
            case TypeKind::Mutex:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Vec:
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
                return t.elem && is_canonical_type_well_formed(*t.elem, false, depth + 1);
            case TypeKind::FnPtr: {
                if (!t.elem || !is_canonical_type_well_formed(*t.elem, /*allow_void=*/true, depth + 1)) {
                    return false;
                }
                for (const auto& pt : t.fn_params) {
                    if (!is_canonical_type_well_formed(pt, false, depth + 1)) return false;
                }
                return true;
            }
            case TypeKind::Atomic:
                return t.elem && is_atomic_elem(t.elem->kind);
            case TypeKind::ThreadHandle:
                return t.elem &&
                       is_canonical_type_well_formed(*t.elem, /*allow_void=*/true, depth + 1);
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                return false;
        }
        return false;
    }

    bool is_valid_value_type(const TelosType& t) const {
        return t.kind != TypeKind::Void && is_type_well_formed(t, false);
    }

    bool is_valid_canonical_value_type(const TelosType& t) const {
        return t.kind != TypeKind::Void && is_canonical_type_well_formed(t, false);
    }

    // Iterative worklist over CANONICAL TelosTypes; decouples single-type expression depth
    // (bounded by kMaxTypeDepth) from declaration graph depth while failing closed (true)
    // on unresolved aggregates or excessive single-type nesting depth.
    bool contains_slice_type_canonical(const TelosType& root) const {
        struct WorkItem {
            const TelosType* ty;
            uint32_t type_depth;
        };
        std::vector<WorkItem> stack;
        stack.push_back(WorkItem{&root, 0});
        std::unordered_set<std::string> visited_structs;
        std::unordered_set<std::string> visited_enums;

        while (!stack.empty()) {
            const WorkItem cur = stack.back();
            stack.pop_back();
            if (cur.ty == nullptr) {
                continue;
            }
            if (cur.type_depth > kMaxTypeDepth) {
                return true;  // Fail closed on excessive single-type nesting depth
            }
            const TelosType& t = *cur.ty;
            switch (t.kind) {
                case TypeKind::Slice:
                    return true;
                case TypeKind::Void:
                case TypeKind::Bool:
                case TypeKind::I32:
                case TypeKind::I64:
                case TypeKind::U8:
                case TypeKind::U32:
                case TypeKind::U64:
                case TypeKind::F32:
                case TypeKind::F64:
                case TypeKind::StrZ:
                case TypeKind::Handle:
                case TypeKind::Atomic:
                case TypeKind::Arena:
                case TypeKind::CondVar:
                case TypeKind::FnPtr:
                    break;
                case TypeKind::Own:
                case TypeKind::Ref:
                case TypeKind::MutRef:
                case TypeKind::MutSlice:
                case TypeKind::Box:
                case TypeKind::Buf:
                case TypeKind::StackBuf:
                case TypeKind::Mutex:
                case TypeKind::RwLock:
                case TypeKind::Arc:
                case TypeKind::Vec:
                case TypeKind::ThreadHandle:
                    if (t.elem) {
                        stack.push_back(WorkItem{t.elem.get(), cur.type_depth + 1});
                    }
                    break;
                case TypeKind::Result:
                    if (t.elem) {
                        stack.push_back(WorkItem{t.elem.get(), cur.type_depth + 1});
                    }
                    if (t.err_type) {
                        stack.push_back(WorkItem{t.err_type.get(), cur.type_depth + 1});
                    }
                    break;
                case TypeKind::Struct: {
                    const auto it = canonical_structs_.find(t.name);
                    if (it == canonical_structs_.end()) {
                        return true;  // Fail closed on unresolved struct
                    }
                    if (!visited_structs.insert(t.name).second) {
                        break;
                    }
                    for (const auto& f : it->second.fields) {
                        stack.push_back(WorkItem{&f.type, 0});
                    }
                    break;
                }
                case TypeKind::Enum: {
                    const auto it = canonical_enums_.find(t.name);
                    if (it == canonical_enums_.end()) {
                        return true;  // Fail closed on unresolved enum
                    }
                    if (!visited_enums.insert(t.name).second) {
                        break;
                    }
                    for (const auto& v : it->second.variants) {
                        if (v.payload.has_value()) {
                            stack.push_back(WorkItem{&(*v.payload), 0});
                        }
                    }
                    break;
                }
                case TypeKind::TypeParam:
                case TypeKind::TypeApp:
                    return true;  // Fail closed on unspecialized generic
            }
        }
        return false;
    }

    bool contains_slice_type_local(const TelosType& local_t) const {
        return contains_slice_type_canonical(canonicalize_local_type(local_t));
    }

    bool validate_type(const TelosType& t,
                       const std::string& path,
                       bool allow_void,
                       bool forbid_borrow,
                       uint32_t depth = 0,
                       const char* borrow_err_code = "BorrowInAggregate",
                       bool forbid_thread_handle = true) {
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
            case TypeKind::U32:
            case TypeKind::U64:
            case TypeKind::F32:
            case TypeKind::F64:
            case TypeKind::StrZ:
            case TypeKind::Arena:
            case TypeKind::CondVar:
                return true;
            case TypeKind::Struct: {
                if (t.name.empty() || !direct_structs_.contains(t.name)) {
                    emit_unknown_type_diag(t.name, path, "struct", struct_name_vocab_);
                    return false;
                }
                if (imported_private_structs_.contains(t.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "VisibilityViolation", path,
                        "Cannot reference private imported struct '" + t.name + "'",
                        "public struct", t.name));
                    return false;
                }
                return true;
            }
            case TypeKind::Enum: {
                if (t.name.empty() || !direct_enums_.contains(t.name)) {
                    emit_unknown_type_diag(t.name, path, "enum", enum_name_vocab_);
                    return false;
                }
                if (imported_private_enums_.contains(t.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "VisibilityViolation", path,
                        "Cannot reference private imported enum '" + t.name + "'",
                        "public enum", t.name));
                    return false;
                }
                return true;
            }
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
                    ok = validate_type(*t.elem, path + ".ok", false, true, depth + 1, "BorrowInAggregate", true) && ok;
                }
                if (!t.err_type) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".err",
                        "Result type missing err type", "non-void TelosType", "null"));
                    ok = false;
                } else {
                    ok = validate_type(*t.err_type, path + ".err", false, true, depth + 1, "BorrowInAggregate", true) && ok;
                }
                return ok;
            }
            case TypeKind::Slice:
            case TypeKind::Own:
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "Compound type '" + std::string(primitive_type_to_string(t.kind)) +
                            "' missing inner type",
                        "non-void TelosType", "null"));
                    return false;
                }
                return validate_type(*t.elem, path + ".elem", false, true, depth + 1, "BorrowInAggregate", true);
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::Mutex:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Vec: {
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "Compound type '" + std::string(primitive_type_to_string(t.kind)) +
                            "' missing inner type",
                        "non-void TelosType", "null"));
                    return false;
                }
                const bool elem_ok = validate_type(*t.elem, path + ".elem", false, true, depth + 1,
                                                   "BorrowInAggregate", true);
                if (elem_ok && contains_slice_type_local(*t.elem)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem",
                        "Container type '" + std::string(primitive_type_to_string(t.kind)) +
                            "' cannot store borrowed slice type '" + type_to_string(*t.elem) + "'",
                        "owned or copy element type without slice",
                        type_to_string(*t.elem)));
                    return false;
                }
                return elem_ok;
            }
            case TypeKind::FnPtr: {
                bool ok = true;
                for (size_t i = 0; i < t.fn_params.size(); ++i) {
                    ok = validate_type(t.fn_params[i], path + ".params[" + std::to_string(i) + "]",
                                       /*allow_void=*/false, /*forbid_borrow=*/false, depth + 1,
                                       "InvalidFnPtrParam", /*forbid_thread_handle=*/true) && ok;
                }
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".ret",
                        "FnPtr missing return type", "TelosType", "null"));
                    return false;
                }
                ok = validate_type(*t.elem, path + ".ret", /*allow_void=*/true,
                                   /*forbid_borrow=*/true, depth + 1, "EscapingBorrow", true) && ok;
                return ok;
            }
            case TypeKind::StackBuf: {
                bool ok = true;
                if (t.array_len < 1 || t.array_len > 1048576ULL) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidStackBufLen", path + ".len",
                        "stack_buf length must be in [1, 1048576] (got " +
                            std::to_string(t.array_len) + ")",
                        "1..1048576", std::to_string(t.array_len)));
                    ok = false;
                }
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "stack_buf missing inner element type", "scalar or copy TelosType", "null"));
                    return false;
                }
                const bool elem_ok = validate_type(*t.elem, path + ".elem", false, true, depth + 1,
                                                   "BorrowInAggregate", true);
                if (elem_ok) {
                    const TelosType ce = canonicalize_local_type(*t.elem);
                    if (contains_slice_type_canonical(ce) || !is_copy_type(*t.elem, mod_, imports_)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidStackBufElem", path + ".elem",
                            "stack_buf element type '" + type_to_string(*t.elem) +
                                "' must be a scalar or Copy type without slices",
                            "scalar or Copy type", type_to_string(*t.elem)));
                        ok = false;
                    }
                }
                return ok && elem_ok;
            }
            case TypeKind::Atomic:
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "Atomic type missing inner type", "bool | i32 | i64 | u32 | u64", "null"));
                    return false;
                }
                if (!is_atomic_elem(t.elem->kind)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidAtomicType", path + ".elem",
                        "atomic<T> element type '" + type_to_string(*t.elem) +
                            "' must be bool, i32, i64, u32, or u64",
                        "bool | i32 | i64 | u32 | u64", type_to_string(*t.elem)));
                    return false;
                }
                return true;
            case TypeKind::MutSlice: {
                if (forbid_borrow) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        borrow_err_code,
                        path,
                        "Borrowed mutable slice type '" + type_to_string(t) +
                            "' is not permitted here (mut_slice is second-class: parameters and call arguments only)",
                        "non-borrow value type",
                        type_to_string(t)));
                    return false;
                }
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "MutSlice type missing element type", "non-void TelosType", "null"));
                    return false;
                }
                const bool elem_ok = validate_type(*t.elem, path + ".elem", false, true, depth + 1,
                                                   "BorrowInAggregate", true);
                if (elem_ok && contains_slice_type_local(*t.elem)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem",
                        "mut_slice cannot hold borrowed slice type '" + type_to_string(*t.elem) +
                            "' (prevents out-param slice smuggling)",
                        "owned or copy element type without slice",
                        type_to_string(*t.elem)));
                    return false;
                }
                return elem_ok;
            }
            case TypeKind::Ref:
            case TypeKind::MutRef: {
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
                const bool elem_ok = validate_type(*t.elem, path + ".elem", false, true, depth + 1,
                                                   "NestedBorrow", true);
                if (t.kind == TypeKind::MutRef && elem_ok && contains_slice_type_local(*t.elem)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem",
                        "mut_ref cannot target type '" + type_to_string(*t.elem) +
                            "' containing borrowed slice (prevents out-param slice smuggling)",
                        "owned or copy target type without slice",
                        type_to_string(*t.elem)));
                    return false;
                }
                return elem_ok;
            }
            case TypeKind::ThreadHandle:
                if (forbid_thread_handle) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "InvalidThreadHandleUsage",
                        path,
                        "thread_handle<R> is strictly a local scoped handle and cannot appear in returns, parameters, externs, or aggregates",
                        "non-thread_handle type",
                        type_to_string(t)));
                    return false;
                }
                if (!t.elem) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidType", path + ".elem",
                        "ThreadHandle type missing result type", "TelosType", "null"));
                    return false;
                }
                return validate_type(*t.elem, path + ".elem", /*allow_void=*/true, /*forbid_borrow=*/true,
                                     depth + 1, "BorrowInAggregate", /*forbid_thread_handle=*/true);
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "UnspecializedGeneric",
                    path,
                    "Unspecialized generic type '" + type_to_string(t) +
                        "' reached TypeChecker (must run TelosMonomorphizer first)",
                    "concrete TelosType",
                    type_to_string(t)));
                return false;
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
                if (canonical_structs_.contains(t.name)) {
                    deps.push_back(t.name);
                }
                break;
            case TypeKind::Enum:
                if (canonical_enums_.contains(t.name)) {
                    deps.push_back(t.name);
                }
                break;
            case TypeKind::Result:
                if (t.elem) collect_value_type_deps(*t.elem, deps, depth + 1);
                if (t.err_type) collect_value_type_deps(*t.err_type, deps, depth + 1);
                break;
            case TypeKind::Own:
            case TypeKind::Mutex:
            case TypeKind::RwLock:
            case TypeKind::Atomic:
            case TypeKind::StackBuf:
                if (t.elem) collect_value_type_deps(*t.elem, deps, depth + 1);
                break;
            case TypeKind::Slice:
            case TypeKind::MutSlice:
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::Arena:
            case TypeKind::CondVar:
            case TypeKind::Arc:
            case TypeKind::Vec:
            case TypeKind::FnPtr:
            case TypeKind::ThreadHandle:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Handle:
            case TypeKind::Void:
            case TypeKind::Bool:
            case TypeKind::I32:
            case TypeKind::I64:
            case TypeKind::U8:
            case TypeKind::U32:
            case TypeKind::U64:
            case TypeKind::F32:
            case TypeKind::F64:
            case TypeKind::StrZ:
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                // Pointer-indirected / fixed-size types do not form value-size cycles.
                break;
        }
    }

    void emit_unknown_type_diag(const std::string& name,
                                const std::string& path,
                                const char* kind_label,
                                std::span<const std::string_view> vocab) {
        if (name.find("::") != std::string::npos) {
            if (!split_qualified_name(name).has_value()) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "InvalidQualifiedName", path,
                    "Malformed qualified " + std::string(kind_label) + " name '" + name + "'",
                    "<alias>::<TypeName>", name));
            } else {
                diags_.push_back(make_diag(
                    ErrorCode::UnknownOp, "UnknownImportedSymbol", path,
                    "Reference to unknown imported " + std::string(kind_label) + " '" + name + "'",
                    "imported public " + std::string(kind_label) + " name",
                    name, dendron::synth::rank_candidates(name, vocab, 5)));
            }
        } else {
            diags_.push_back(make_diag(
                ErrorCode::UnknownOp, "UnknownType", path,
                "Reference to undeclared " + std::string(kind_label) + " type '" + name + "'",
                "declared " + std::string(kind_label) + " name",
                name, dendron::synth::rank_candidates(name, vocab, 5)));
        }
    }

    void check_public_signature_visibility(const TelosType& t,
                                           const std::string& path,
                                           const std::string& owner_desc,
                                           uint32_t depth = 0) {
        if (depth > kMaxTypeDepth) {
            return;
        }
        if (t.kind == TypeKind::Struct && t.name.find("::") == std::string::npos) {
            if (const auto it = local_struct_vis_.find(t.name);
                it != local_struct_vis_.end() && it->second == Visibility::Private) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "VisibilityViolation", path,
                    "Public " + owner_desc + " cannot expose private struct '" + t.name + "'",
                    "public struct type", t.name));
            }
        } else if (t.kind == TypeKind::Enum && t.name.find("::") == std::string::npos) {
            if (const auto it = local_enum_vis_.find(t.name);
                it != local_enum_vis_.end() && it->second == Visibility::Private) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "VisibilityViolation", path,
                    "Public " + owner_desc + " cannot expose private enum '" + t.name + "'",
                    "public enum type", t.name));
            }
        }
        if (t.elem) {
            check_public_signature_visibility(*t.elem, path, owner_desc, depth + 1);
        }
        if (t.err_type) {
            check_public_signature_visibility(*t.err_type, path, owner_desc, depth + 1);
        }
    }

    void check_public_contract_visibility(const Expr& expr,
                                          const std::string& path,
                                          const std::string& owner_desc,
                                          const std::unordered_set<std::string>& shadowed_vars,
                                          uint32_t depth = 0) {
        if (depth > kMaxIrDepth) {
            return;
        }
        auto check_var_global = [&](const std::string& name, const std::string& vpath) {
            if (name.find("::") == std::string::npos && !shadowed_vars.contains(name)) {
                if (const auto it = local_global_vis_.find(name);
                    it != local_global_vis_.end() && it->second == Visibility::Private) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "VisibilityViolation", vpath,
                        "Public " + owner_desc + " contract cannot reference private global '" +
                            name + "'",
                        "public global", name));
                }
            }
        };
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Var>) {
                    check_var_global(node.name, path + ".name");
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BorrowMut> ||
                                     std::is_same_v<T, Expr::BufAsSlice> ||
                                     std::is_same_v<T, Expr::BufAsMutSlice>) {
                    check_var_global(node.var_name, path + ".var_name");
                } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                    if (node.callee_id.find("::") == std::string::npos) {
                        if (const auto it = local_func_vis_.find(node.callee_id);
                            it != local_func_vis_.end() && it->second == Visibility::Private) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "VisibilityViolation",
                                path + ".callee_id",
                                "Public " + owner_desc +
                                    " contract cannot reference private function '" +
                                    node.callee_id + "'",
                                "public function", node.callee_id));
                        }
                    }
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        check_public_contract_visibility(
                            node.args[i], path + ".args[" + std::to_string(i) + "]",
                            owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    if (node.type_name.find("::") == std::string::npos) {
                        if (const auto it = local_struct_vis_.find(node.type_name);
                            it != local_struct_vis_.end() && it->second == Visibility::Private) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "VisibilityViolation",
                                path + ".type_name",
                                "Public " + owner_desc +
                                    " contract cannot reference private struct '" +
                                    node.type_name + "'",
                                "public struct", node.type_name));
                        }
                    }
                    for (size_t i = 0; i < node.field_values.size(); ++i) {
                        check_public_contract_visibility(
                            node.field_values[i],
                            path + ".field_values[" + std::to_string(i) + "]",
                            owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.enum_name.find("::") == std::string::npos) {
                        if (const auto it = local_enum_vis_.find(node.enum_name);
                            it != local_enum_vis_.end() && it->second == Visibility::Private) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "VisibilityViolation",
                                path + ".enum_name",
                                "Public " + owner_desc +
                                    " contract cannot reference private enum '" +
                                    node.enum_name + "'",
                                "public enum", node.enum_name));
                        }
                    }
                    if (node.payload) {
                        check_public_contract_visibility(
                            *node.payload, path + ".payload", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand) {
                        check_public_contract_visibility(
                            *node.operand, path + ".operand", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) {
                        check_public_contract_visibility(
                            *node.lhs, path + ".lhs", owner_desc, shadowed_vars, depth + 1);
                    }
                    if (node.rhs) {
                        check_public_contract_visibility(
                            *node.rhs, path + ".rhs", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) {
                        check_public_contract_visibility(
                            *node.base, path + ".base", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    check_public_signature_visibility(node.ok_type, path + ".ok_type", owner_desc);
                    check_public_signature_visibility(node.err_type, path + ".err_type", owner_desc);
                    if (node.value) {
                        check_public_contract_visibility(
                            *node.value, path + ".value", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) {
                        check_public_contract_visibility(
                            *node.slice, path + ".slice", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (node.slice) {
                        check_public_contract_visibility(
                            *node.slice, path + ".slice", owner_desc, shadowed_vars, depth + 1);
                    }
                    if (node.index) {
                        check_public_contract_visibility(
                            *node.index, path + ".index", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    if (node.slice) {
                        check_public_contract_visibility(
                            *node.slice, path + ".slice", owner_desc, shadowed_vars, depth + 1);
                    }
                    if (node.offset) {
                        check_public_contract_visibility(
                            *node.offset, path + ".offset", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice) {
                        check_public_contract_visibility(
                            *node.slice, path + ".slice", owner_desc, shadowed_vars, depth + 1);
                    }
                    if (node.start) {
                        check_public_contract_visibility(
                            *node.start, path + ".start", owner_desc, shadowed_vars, depth + 1);
                    }
                    if (node.len) {
                        check_public_contract_visibility(
                            *node.len, path + ".len", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (node.operand) {
                        check_public_contract_visibility(
                            *node.operand, path + ".operand", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                     std::is_same_v<T, Expr::BitCast>) {
                    check_public_signature_visibility(
                        node.target_type, path + ".target_type", owner_desc);
                    if (node.operand) {
                        check_public_contract_visibility(
                            *node.operand, path + ".operand", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    check_public_signature_visibility(
                        node.elem_type, path + ".elem_type", owner_desc);
                    if (node.value) {
                        check_public_contract_visibility(
                            *node.value, path + ".value", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    check_public_signature_visibility(
                        node.elem_type, path + ".elem_type", owner_desc);
                    if (node.len) {
                        check_public_contract_visibility(
                            *node.len, path + ".len", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) {
                        check_public_contract_visibility(
                            *node.buf, path + ".buf", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                     std::is_same_v<T, Expr::AtomicNew>) {
                    check_public_signature_visibility(
                        node.elem_type, path + ".elem_type", owner_desc);
                    if (node.init) {
                        check_public_contract_visibility(
                            *node.init, path + ".init", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (node.target) {
                        check_public_contract_visibility(
                            *node.target, path + ".target", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if (node.target) {
                        check_public_contract_visibility(
                            *node.target, path + ".target", owner_desc, shadowed_vars, depth + 1);
                    }
                    if (node.delta) {
                        check_public_contract_visibility(
                            *node.delta, path + ".delta", owner_desc, shadowed_vars, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (node.target) {
                        check_public_contract_visibility(
                            *node.target, path + ".target", owner_desc, shadowed_vars, depth + 1);
                    }
                    if (node.expected) {
                        check_public_contract_visibility(
                            *node.expected, path + ".expected", owner_desc, shadowed_vars, depth + 1);
                    }
                    if (node.desired) {
                        check_public_contract_visibility(
                            *node.desired, path + ".desired", owner_desc, shadowed_vars, depth + 1);
                    }
                }
            },
            expr.node);
    }

    void validate_imports_and_load_imported_types() {
        std::unordered_map<std::string, size_t> seen_aliases;
        for (size_t i = 0; i < mod_.imports.size(); ++i) {
            const auto& imp = mod_.imports[i];
            const std::string ipath = "$.imports[" + std::to_string(i) + "]";
            if (imp.module_name.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr, "UnknownImportModule", ipath + ".module_name",
                    "Import module_name must not be empty", "module name", ""));
                continue;
            }
            if (imp.module_name == mod_.module_name) {
                const std::string cyc = mod_.module_name + " -> " + mod_.module_name;
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "CircularModuleImport", ipath + ".module_name",
                    "Module '" + mod_.module_name + "' cannot import itself: " + cyc,
                    "acyclic module import", cyc));
                continue;
            }
            const std::string alias(imp.effective_alias());
            if (!is_valid_identifier(alias)) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "InvalidIdentifier",
                    ipath + (imp.alias.empty() ? ".module_name" : ".alias"),
                    "Import alias '" + alias + "' is not a valid identifier",
                    "[A-Za-z_][A-Za-z0-9_]*", alias));
                continue;
            }
            if (seen_aliases.contains(alias)) {
                diags_.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateImportAlias", ipath + ".alias",
                    "Duplicate import alias '" + alias + "'", "unique import alias", alias));
                continue;
            }
            seen_aliases.emplace(alias, i);
            if (imports_ != nullptr) {
                const auto* view = imports_->find_module_by_alias(alias);
                if (view == nullptr) {
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownOp, "UnknownImportModule", ipath + ".module_name",
                        "Imported module '" + imp.module_name + "' (alias '" + alias +
                            "') not found in ImportedSymbolTable",
                        "resolved imported module", imp.module_name));
                } else if (view->module_name != imp.module_name) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "UnknownImportModule",
                        ipath + ".module_name",
                        "Import alias '" + alias + "' expects module '" + imp.module_name +
                            "', but ImportedSymbolTable bound it to '" + view->module_name + "'",
                        imp.module_name, view->module_name));
                }
            }
        }

        if (imports_ == nullptr) {
            return;
        }

        // Load transitive canonical type definitions first (includes un-exported selective helpers
        // and transitive cross-module types without exposing them in direct_structs_/direct_enums_).
        for (const auto& [ckey, sd] : imports_->canonical_structs) {
            canonical_structs_.emplace(ckey, sd);
        }
        for (const auto& [ckey, ed] : imports_->canonical_enums) {
            canonical_enums_.emplace(ckey, ed);
        }

        for (const auto& [alias, view] : imports_->modules_by_alias) {
            for (const auto& s : view.structs) {
                const std::string qname = alias + "::" + s.name;
                const std::string ckey = view.module_name + "::" + s.name;
                direct_structs_.emplace(qname, ckey);
                canonical_structs_.try_emplace(ckey, s);
                struct_name_order_.push_back(qname);
                if (s.visibility != Visibility::Public) {
                    imported_private_structs_.insert(qname);
                }
            }
            for (const auto& e : view.enums) {
                const std::string qname = alias + "::" + e.name;
                const std::string ckey = view.module_name + "::" + e.name;
                direct_enums_.emplace(qname, ckey);
                canonical_enums_.try_emplace(ckey, e);
                enum_name_order_.push_back(qname);
                if (e.visibility != Visibility::Public) {
                    imported_private_enums_.insert(qname);
                }
            }
        }
    }

    void validate_type_decls() {
        std::unordered_map<std::string, std::string> all_type_paths;
        std::unordered_map<std::string, std::string> canon_key_paths;
        validate_imports_and_load_imported_types();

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
                    const std::string ckey = mod_.module_name + "::" + s.name;
                    all_type_paths.emplace(s.name, path);
                    canon_key_paths.emplace(ckey, path);
                    direct_structs_.emplace(s.name, ckey);
                    local_struct_vis_.emplace(s.name, s.visibility);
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
                    const std::string ckey = mod_.module_name + "::" + e.name;
                    all_type_paths.emplace(e.name, path);
                    canon_key_paths.emplace(ckey, path);
                    direct_enums_.emplace(e.name, ckey);
                    local_enum_vis_.emplace(e.name, e.visibility);
                    enum_name_order_.push_back(e.name);
                }
            }
        }

        // Now that direct_structs_/direct_enums_ contain all local & imported names, populate
        // canonical_structs_/canonical_enums_ for local declarations with canonicalized field types.
        for (const auto& s : mod_.structs) {
            if (!s.name.empty() && direct_structs_.contains(s.name)) {
                const std::string ckey = direct_structs_.at(s.name);
                if (!canonical_structs_.contains(ckey)) {
                    StructDecl canon = s;
                    for (auto& f : canon.fields) {
                        f.type = canonicalize_local_type(f.type);
                    }
                    canonical_structs_.emplace(ckey, std::move(canon));
                }
            }
        }
        for (const auto& e : mod_.enums) {
            if (!e.name.empty() && direct_enums_.contains(e.name)) {
                const std::string ckey = direct_enums_.at(e.name);
                if (!canonical_enums_.contains(ckey)) {
                    EnumDecl canon = e;
                    for (auto& v : canon.variants) {
                        if (v.payload.has_value()) {
                            v.payload = canonicalize_local_type(*v.payload);
                        }
                    }
                    canonical_enums_.emplace(ckey, std::move(canon));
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

        // Validate struct fields & alignment
        auto is_valid_align = [](uint32_t a) noexcept {
            return a == 0 || (a >= 1 && a <= 4096 && (a & (a - 1)) == 0);
        };
        for (size_t i = 0; i < mod_.structs.size(); ++i) {
            const auto& s = mod_.structs[i];
            const std::string path = "$.structs[" + std::to_string(i) + "]";
            if (!is_valid_align(s.align_bytes)) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "InvalidAlignment", path + ".align",
                    "Struct '" + s.name + "' alignment " + std::to_string(s.align_bytes) +
                        " must be a power of two in [1, 4096]",
                    "power of 2 in [1, 4096]", std::to_string(s.align_bytes)));
            }
            std::unordered_set<std::string> seen_fields;
            for (size_t j = 0; j < s.fields.size(); ++j) {
                const auto& f = s.fields[j];
                const std::string fpath = path + ".fields[" + std::to_string(j) + "]";
                if (!is_valid_align(f.align_bytes)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidAlignment", fpath + ".align",
                        "Field '" + f.name + "' alignment " + std::to_string(f.align_bytes) +
                            " must be a power of two in [1, 4096]",
                        "power of 2 in [1, 4096]", std::to_string(f.align_bytes)));
                }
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
                if (s.visibility == Visibility::Public) {
                    check_public_signature_visibility(
                        f.type, fpath + ".type", "struct '" + s.name + "'");
                }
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
                    if (e.visibility == Visibility::Public) {
                        check_public_signature_visibility(
                            *v.payload, vpath + ".payload", "enum '" + e.name + "'");
                    }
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
            if (auto sit = canonical_structs_.find(type_name); sit != canonical_structs_.end()) {
                for (const auto& f : sit->second.fields) {
                    collect_value_type_deps(f.type, deps);
                }
            } else if (auto eit = canonical_enums_.find(type_name); eit != canonical_enums_.end()) {
                for (const auto& v : eit->second.variants) {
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
                        const std::string tpath = canon_key_paths.contains(frame.type_name)
                                                      ? canon_key_paths.at(frame.type_name)
                                                      : "$";
                        const std::string local_prefix = mod_.module_name + "::";
                        auto disp = [&](const std::string& ckey) -> std::string {
                            if (ckey.size() > local_prefix.size() &&
                                ckey.rfind(local_prefix, 0) == 0) {
                                return ckey.substr(local_prefix.size());
                            }
                            return ckey;
                        };
                        const std::string lhs_disp = disp(frame.type_name);
                        const std::string rhs_disp = disp(dep);
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "RecursiveType",
                            tpath,
                            "Recursive value type cycle detected involving '" + lhs_disp +
                                "' and '" + rhs_disp + "'",
                            "acyclic value type definition",
                            lhs_disp + " -> " + rhs_disp));
                    }
                } else if (c == 0) {
                    color[dep] = 1;  // On-stack
                    stack.push_back(DfsFrame{dep, collect_deps_for(dep), 0});
                }
            }
        };

        for (const auto& s : mod_.structs) {
            if (!s.name.empty() && direct_structs_.contains(s.name)) {
                const std::string& ckey = direct_structs_.at(s.name);
                if (color[ckey] == 0) {
                    run_dfs(ckey);
                }
            }
        }
        for (const auto& e : mod_.enums) {
            if (!e.name.empty() && direct_enums_.contains(e.name)) {
                const std::string& ckey = direct_enums_.at(e.name);
                if (color[ckey] == 0) {
                    run_dfs(ckey);
                }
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
        if (mod_.ir_version < 1 || mod_.ir_version > kMaxIrVersion) {
            diags_.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "InvalidIrVersion",
                "$.ir_version",
                "Unsupported Telos IR version " + std::to_string(mod_.ir_version),
                "1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13",
                std::to_string(mod_.ir_version)));
        }
        if (uses_v13_features(mod_) && mod_.ir_version < 13) {
            diags_.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "IrVersionFeatureUnsupported",
                "$.ir_version",
                "Constant-time and secret parameter annotations require ir_version >= 13 (found ir_version " +
                    std::to_string(mod_.ir_version) + ")",
                "13",
                std::to_string(mod_.ir_version)));
        }
        if (uses_v12_features(mod_) && mod_.ir_version < 12) {
            diags_.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "InvalidIrVersion",
                "$.ir_version",
                "Struct refinement invariants require ir_version >= 12 (found ir_version " +
                    std::to_string(mod_.ir_version) + ")",
                "12",
                std::to_string(mod_.ir_version)));
        }
        if (uses_v7_features(mod_) && mod_.ir_version < 7) {
            diags_.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "InvalidIrVersion",
                "$.ir_version",
                "Systems memory primitives (align, stack_buf, linear_handle/struct) require ir_version >= 7 (found ir_version " +
                    std::to_string(mod_.ir_version) + ")",
                "7",
                std::to_string(mod_.ir_version)));
        }
        if (uses_v6_features(mod_)) {
            if (mod_.ir_version < 6) {
                diags_.push_back(make_diag(
                    ErrorCode::EnumConstraintViolation,
                    "InvalidIrVersion",
                    "$.ir_version",
                    "Generic IR features require ir_version >= 6 (found ir_version " +
                        std::to_string(mod_.ir_version) + ")",
                    "6",
                    std::to_string(mod_.ir_version)));
            }
            diags_.push_back(make_diag(
                ErrorCode::DomainValidationFailed,
                "UnspecializedGeneric",
                "$",
                "Module contains unspecialized generic declarations or type arguments (must run TelosMonomorphizer before TypeChecker)",
                "monomorphized concrete TelosModule",
                mod_.module_name));
            return;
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

        // Register imported globals and functions from ImportedSymbolTable.
        if (imports_ != nullptr) {
            for (const auto& [alias, view] : imports_->modules_by_alias) {
                for (const auto& g : view.globals) {
                    if (!g.name.empty()) {
                        const std::string qname = alias + "::" + g.name;
                        globals_by_name_.emplace(qname, g.type);
                        if (g.visibility != Visibility::Public) {
                            imported_private_globals_.insert(qname);
                        }
                    }
                    if (!g.id.empty() && g.id != g.name) {
                        const std::string qid = alias + "::" + g.id;
                        globals_by_name_.emplace(qid, g.type);
                        if (g.visibility != Visibility::Public) {
                            imported_private_globals_.insert(qid);
                        }
                    }
                }
                for (const auto& fn : view.functions) {
                    const std::string qid = alias + "::" + fn.id;
                    symbols_.emplace(qid,
                                     SymbolInfo{
                                         qid,
                                         fn.params,
                                         fn.ret_type,
                                         fn.effects & EffectBits::AllKnown,
                                         false,
                                         fn.visibility,
                                         true,
                                     });
                    symbol_id_order_.push_back(qid);
                    fn_id_order_.push_back(qid);
                    imported_funcs_.emplace(qid, &fn);
                }
            }
        }

        std::unordered_set<std::string> all_decl_ids;
        for (size_t i = 0; i < mod_.globals.size(); ++i) {
            const auto& g = mod_.globals[i];
            const std::string path = "$.globals[" + std::to_string(i) + "]";

            if (g.id.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr, "EmptySymbolId", path + ".id",
                    "Global declaration id must not be empty", "non-empty symbol id", ""));
            } else if (!all_decl_ids.insert(g.id).second) {
                diags_.push_back(make_diag(
                    ErrorCode::DuplicateDefinition, "DuplicateSymbolId", path + ".id",
                    "Duplicate symbol id '" + g.id + "'", "unique symbol id", g.id));
            }

            bool name_ok = false;
            if (g.name.empty()) {
                diags_.push_back(make_diag(
                    ErrorCode::MissingRequiredAttr, "EmptyGlobalName", path + ".name",
                    "Global name must not be empty", "non-empty identifier", ""));
            } else {
                if (!is_valid_identifier(g.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "InvalidIdentifier", path + ".name",
                        "Global name '" + g.name + "' is not a valid identifier",
                        "[A-Za-z_][A-Za-z0-9_]*", g.name));
                } else if (globals_by_name_.contains(g.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DuplicateDefinition, "DuplicateGlobalName", path + ".name",
                        "Duplicate global variable name '" + g.name + "'",
                        "unique global name", g.name));
                } else {
                    name_ok = true;
                }
            }

            bool type_ok = false;
            if (g.type.kind != TypeKind::Mutex && g.type.kind != TypeKind::Atomic &&
                g.type.kind != TypeKind::RwLock && g.type.kind != TypeKind::CondVar) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "InvalidGlobalType", path + ".type",
                    "Global variable '" + g.name + "' must have type mutex<T>, rwlock<T>, condvar, or atomic<T> (bare mutable globals are forbidden)",
                    "mutex<T> | rwlock<T> | condvar | atomic<T>", type_to_string(g.type)));
            } else {
                type_ok = validate_type(g.type, path + ".type", /*allow_void=*/false,
                                        /*forbid_borrow=*/true, 0, "BorrowInAggregate", true);
            }

            if (!is_const_global_init_expr(g.init)) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed, "NonConstantGlobalInit", path + ".init",
                    "Global '" + g.name + "' initializer must be a pure constant expression",
                    "constant expression", "non-constant expression"));
            } else {
                clear_scopes();
                push_scope();
                const auto init_ty = check_expr(g.init, path + ".init", 1, EffectBits::Pure);
                clear_scopes();
                if (type_ok && g.type.kind == TypeKind::CondVar && init_ty.has_value()) {
                    if (init_ty->kind != TypeKind::CondVar) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".init",
                            "Global condvar '" + g.name + "' initializer must be (condvar_new)",
                            "condvar", type_to_string(*init_ty)));
                    }
                } else if (type_ok && g.type.elem && init_ty.has_value()) {
                    const TelosType canon_elem = canonicalize_local_type(*g.type.elem);
                    if (!types_assignable(*init_ty, canon_elem)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".init",
                            "Global '" + g.name + "' initializer type does not match inner type",
                            type_to_string(canon_elem), type_to_string(*init_ty)));
                    }
                }
            }

            if (name_ok && type_ok) {
                globals_by_name_.emplace(g.name, canonicalize_local_type(g.type));
            }
            if (name_ok) {
                local_global_vis_.emplace(g.name, g.visibility);
            }
            if (g.visibility == Visibility::Public) {
                check_public_signature_visibility(
                    g.type, path + ".type", "global '" + g.name + "'");
            }
        }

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
            } else if (symbols_.contains(ext.id) || !all_decl_ids.insert(ext.id).second) {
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
                                     canonicalize_local_params(ext.params),
                                     canonicalize_local_type(ext.ret_type),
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
            if (is_borrow_kind(ext.ret_type.kind)) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "EscapingBorrow",
                    path + ".ret_type",
                    "Extern function '" + ext.c_name + "' cannot return borrowed/slice type '" +
                        type_to_string(ext.ret_type) + "'",
                    "owned or copy return type without slice",
                    type_to_string(ext.ret_type)));
            } else {
                const bool ret_ok = validate_type(ext.ret_type, path + ".ret_type", /*allow_void=*/true,
                                                  /*forbid_borrow=*/false, 0, "EscapingBorrow",
                                                  /*forbid_thread_handle=*/true);
                if (ret_ok && contains_slice_type_local(ext.ret_type)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "EscapingBorrow",
                        path + ".ret_type",
                        "Extern function '" + ext.c_name + "' cannot return borrowed/slice type '" +
                            type_to_string(ext.ret_type) + "'",
                        "owned or copy return type without slice",
                        type_to_string(ext.ret_type)));
                }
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
            } else if (symbols_.contains(fn.id) || !all_decl_ids.insert(fn.id).second) {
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
                                     canonicalize_local_params(fn.params),
                                     canonicalize_local_type(fn.ret_type),
                                     fn.effects & EffectBits::AllKnown,
                                     false,
                                     fn.visibility,
                                     false,
                                 });
                local_func_vis_.emplace(fn.id, fn.visibility);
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
            if ((mod_.ir_version >= 5 || fn.visibility_explicit) &&
                fn.export_c && fn.visibility == Visibility::Private) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "VisibilityViolation",
                    path + ".visibility",
                    "Function '" + fn.name +
                        "' with export_c=true cannot have private visibility",
                    "public",
                    "private"));
            }
            if (fn.visibility == Visibility::Public) {
                for (size_t k = 0; k < fn.params.size(); ++k) {
                    check_public_signature_visibility(
                        fn.params[k].type,
                        path + ".params[" + std::to_string(k) + "].type",
                        "function '" + fn.name + "'");
                }
                check_public_signature_visibility(
                    fn.ret_type, path + ".ret_type", "function '" + fn.name + "'");
            }
            if (is_borrow_kind(fn.ret_type.kind)) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "EscapingBorrow",
                    path + ".ret_type",
                    "Function '" + fn.name + "' cannot return borrowed/slice type '" +
                        type_to_string(fn.ret_type) + "'",
                    "owned or copy return type without slice",
                    type_to_string(fn.ret_type)));
            } else {
                const bool ret_ok = validate_type(fn.ret_type, path + ".ret_type", /*allow_void=*/true,
                                                  /*forbid_borrow=*/false, 0, "EscapingBorrow",
                                                  /*forbid_thread_handle=*/true);
                if (ret_ok && contains_slice_type_local(fn.ret_type)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "EscapingBorrow",
                        path + ".ret_type",
                        "Function '" + fn.name + "' cannot return borrowed/slice type '" +
                            type_to_string(fn.ret_type) + "'",
                        "owned or copy return type without slice",
                        type_to_string(fn.ret_type)));
                }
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

    bool is_global_binding(const std::string& name) const {
        // Scope 0 holds globals (when non-empty). Check if `name` resolves to scope 0 without local shadowing.
        for (size_t i = scopes_.size(); i > 1; --i) {
            if (scopes_[i - 1].contains(name)) {
                return false;
            }
        }
        return !scopes_.empty() && scopes_[0].contains(name) && globals_by_name_.contains(name);
    }

    bool is_lock_guard_var(const std::string& name) const {
        for (size_t i = scopes_.size(); i > 0; --i) {
            if (scopes_[i - 1].contains(name)) {
                return i - 1 < lock_guard_scopes_.size() && lock_guard_scopes_[i - 1].contains(name);
            }
        }
        return false;
    }

    void push_scope() {
        scopes_.emplace_back();
        lock_guard_scopes_.emplace_back();
    }

    void pop_scope() {
        if (!scopes_.empty()) scopes_.pop_back();
        if (!lock_guard_scopes_.empty()) lock_guard_scopes_.pop_back();
    }

    void clear_scopes() {
        scopes_.clear();
        lock_guard_scopes_.clear();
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

    void check_struct_invariants() {
        if (uses_v6_features(mod_)) {
            return;
        }
        for (size_t i = 0; i < mod_.structs.size(); ++i) {
            const auto& s = mod_.structs[i];
            if (s.invariants.empty()) {
                continue;
            }
            const std::string spath = "$.structs[" + std::to_string(i) + "]";

            clear_scopes();
            push_scope();
            std::unordered_set<std::string> field_names;
            for (const auto& f : s.fields) {
                if (!f.name.empty()) {
                    field_names.insert(f.name);
                    if (is_valid_value_type(f.type) && !scopes_.back().contains(f.name)) {
                        scopes_.back().emplace(f.name, canonicalize_local_type(f.type));
                    }
                }
            }

            constexpr uint32_t kInvariantAllowedEffects = EffectBits::Pure | EffectBits::ReadMem;
            for (size_t k = 0; k < s.invariants.size(); ++k) {
                const std::string inv_path = spath + ".invariants[" + std::to_string(k) + "]";
                const size_t diag_start = diags_.size();
                const auto ty = check_expr(s.invariants[k], inv_path, 1, kInvariantAllowedEffects);
                for (size_t d = diag_start; d < diags_.size(); ++d) {
                    if (diags_[d].code == "MissingEffect") {
                        diags_[d].code = "EffectViolation";
                    } else if (diags_[d].code == "UnknownVariable") {
                        diags_[d].code = "UndefinedSymbol";
                    }
                }
                if (ty.has_value() && ty->kind != TypeKind::Bool) {
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        inv_path,
                        "Struct '" + s.name + "' invariant expression must have type 'bool'",
                        "bool",
                        std::string(type_to_string(*ty))));
                }
                if (s.visibility == Visibility::Public) {
                    check_public_contract_visibility(
                        s.invariants[k], inv_path, "struct '" + s.name + "'", field_names);
                }
            }

            clear_scopes();
        }
    }

    void check_extern_contracts() {
        for (size_t i = 0; i < mod_.externs.size(); ++i) {
            const auto& ext = mod_.externs[i];
            if (ext.requires_exprs.empty() && ext.ensures_exprs.empty()) {
                continue;
            }
            const std::string ext_path = "$.externs[" + std::to_string(i) + "]";

            clear_scopes();
            push_scope();
            for (const auto& p : ext.params) {
                if (!p.name.empty() && is_valid_value_type(p.type) && !scopes_.back().contains(p.name)) {
                    scopes_.back().emplace(p.name, canonicalize_local_type(p.type));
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
                    scopes_.back().emplace("result", canonicalize_local_type(ext.ret_type));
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

            clear_scopes();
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

            const std::vector<ParamDecl>* target_params = nullptr;
            const TelosType* target_ret_type = nullptr;
            std::string target_id;
            std::string target_name;
            if (const auto fn_it = fn_index_by_id_.find(test.target_fn_id);
                fn_it != fn_index_by_id_.end()) {
                const FuncDecl& local_target = mod_.functions[fn_it->second];
                const SymbolInfo& sym = symbols_.at(local_target.id);
                target_params = &sym.params;
                target_ret_type = &sym.ret_type;
                target_id = local_target.id;
                target_name = local_target.name;
            } else if (const auto imp_it = imported_funcs_.find(test.target_fn_id);
                       imp_it != imported_funcs_.end()) {
                const ImportedFuncView& imp_target = *imp_it->second;
                if (imp_target.visibility != Visibility::Public) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed, "VisibilityViolation",
                        t_path + ".target_fn_id",
                        "Test '" + test.id + "' cannot target private imported function '" +
                            test.target_fn_id + "'",
                        "public function", test.target_fn_id));
                    continue;
                }
                target_params = &imp_target.params;
                target_ret_type = &imp_target.ret_type;
                target_id = test.target_fn_id;
                target_name = imp_target.name;
            } else {
                const bool is_qual = (test.target_fn_id.find("::") != std::string::npos);
                const bool bad_qual = is_qual && !split_qualified_name(test.target_fn_id).has_value();
                diags_.push_back(make_diag(
                    bad_qual ? ErrorCode::DomainValidationFailed : ErrorCode::UnknownOp,
                    bad_qual ? "InvalidQualifiedName"
                             : (is_qual ? "UnknownImportedSymbol" : "UnknownTestTarget"),
                    t_path + ".target_fn_id",
                    "Test '" + test.id + "' targets unknown function symbol '" + test.target_fn_id + "'",
                    "declared function symbol id",
                    test.target_fn_id,
                    bad_qual ? std::vector<std::string>{}
                             : dendron::synth::rank_candidates(test.target_fn_id, fn_id_vocab_, 5)));
                continue;
            }

            clear_scopes();

            if (test.args.size() != target_params->size()) {
                diags_.push_back(make_diag(
                    ErrorCode::ArityMismatch,
                    "ArgCountMismatch",
                    t_path + ".args",
                    "Test '" + test.id + "' for '" + target_id + "' expects " +
                        std::to_string(target_params->size()) + " argument(s), got " +
                        std::to_string(test.args.size()),
                    std::to_string(target_params->size()),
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
                        "literal (bool, i32, i64, u32, u64, f32, f64, str_z, or negated numeric literal)"));
                    continue;
                }
                if (k < target_params->size() &&
                    is_valid_canonical_value_type((*target_params)[k].type)) {
                    check_test_literal_type(
                        test.args[k],
                        (*target_params)[k].type,
                        arg_path,
                        "Test argument " + std::to_string(k) + " ('" + (*target_params)[k].name +
                            "') does not match parameter type");
                } else {
                    (void)check_expr(test.args[k], arg_path, 1, EffectBits::Pure);
                }
            }

            if (target_ret_type->kind == TypeKind::Void) {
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
                        "Test '" + test.id + "' targeting void function '" + target_name +
                            "' must not specify expected_ret",
                        "no expected_ret for void function",
                        actual_desc));
                }
            } else if (is_valid_canonical_value_type(*target_ret_type)) {
                if (!test.expected_ret.has_value()) {
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        t_path + ".expected_ret",
                        "Test '" + test.id + "' targeting non-void function '" + target_name +
                            "' must specify expected_ret",
                        std::string(type_to_string(*target_ret_type)),
                        "missing"));
                } else if (!is_test_literal(*test.expected_ret)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "NonLiteralTestExpected",
                        t_path + ".expected_ret",
                        "Test expected_ret in test '" + test.id + "' must be a literal expression",
                        "literal (bool, i32, i64, u32, u64, f32, f64, str_z, or negated numeric literal)"));
                } else {
                    check_test_literal_type(
                        *test.expected_ret,
                        *target_ret_type,
                        t_path + ".expected_ret",
                        "Test expected_ret type does not match function '" + target_name +
                            "' return type");
                }
            }
        }
    }

    void check_functions() {
        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            const auto& fn = mod_.functions[i];
            const std::string fn_path = "$.functions[" + std::to_string(i) + "]";

            clear_scopes();
            push_scope();  // Scope 0: module globals
            for (const auto& [gname, gtype] : globals_by_name_) {
                scopes_.back().emplace(gname, gtype);
            }
            push_scope();  // Scope 1: function parameters & root locals
            std::unordered_set<std::string> param_names;
            for (const auto& p : fn.params) {
                if (!p.name.empty()) {
                    param_names.insert(p.name);
                    if (is_valid_value_type(p.type) && !scopes_.back().contains(p.name)) {
                        scopes_.back().emplace(p.name, canonicalize_local_type(p.type));
                    }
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
                if (fn.visibility == Visibility::Public) {
                    check_public_contract_visibility(
                        fn.requires_exprs[k], r_path, "function '" + fn.name + "'", param_names);
                }
            }

            // Validate ensures contracts (pure, bool, parameter scope + optional 'result')
            if (!fn.ensures_exprs.empty()) {
                bool pushed_result_scope = false;
                std::unordered_set<std::string> ensures_shadowed = param_names;
                if (is_valid_value_type(fn.ret_type) && !scopes_.back().contains("result")) {
                    push_scope();
                    scopes_.back().emplace("result", canonicalize_local_type(fn.ret_type));
                    ensures_shadowed.insert("result");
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
                    if (fn.visibility == Visibility::Public) {
                        check_public_contract_visibility(
                            fn.ensures_exprs[k], e_path, "function '" + fn.name + "'",
                            ensures_shadowed);
                    }
                }
                if (pushed_result_scope) {
                    pop_scope();
                }
            }

            // Validate optional function decreases termination measure (pure, i32|i64, param scope)
            if (fn.decreases_expr.has_value()) {
                const std::string d_path = fn_path + ".decreases";
                const auto d_ty = check_expr(*fn.decreases_expr, d_path, 1, EffectBits::Pure);
                if (d_ty.has_value() && !is_signed_int(d_ty->kind)) {
                    diags_.push_back(make_diag(
                        ErrorCode::TypeMismatch,
                        "TypeMismatch",
                        d_path,
                        "Function 'decreases' measure must have type 'i32' or 'i64'",
                        "i32 | i64",
                        std::string(type_to_string(*d_ty))));
                }
                if (fn.visibility == Visibility::Public) {
                    check_public_contract_visibility(
                        *fn.decreases_expr, d_path, "function '" + fn.name + "'", param_names);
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

            clear_scopes();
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
                    bool valid_var_type =
                        validate_type(node.type, path + ".type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, 0, "EscapingBorrow",
                                      /*forbid_thread_handle=*/false);
                    const TelosType canon_var_type = canonicalize_local_type(node.type);
                    if (valid_var_type && contains_slice_type_canonical(canon_var_type)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "EscapingBorrow",
                            path + ".type",
                            "Local variable '" + node.name +
                                "' cannot store borrowed slice type '" +
                                type_to_string(node.type) + "'",
                            "owned or copy local variable type without slice",
                            type_to_string(node.type)));
                        valid_var_type = false;
                    }

                    // Type-check init BEFORE binding `name` so `let x = x` cannot self-resolve.
                    if (node.init.has_value()) {
                        const auto init_ty =
                            check_expr(*node.init, path + ".init", depth + 1, allowed_effects);
                        if (init_ty.has_value() && valid_var_type && !types_assignable(*init_ty, canon_var_type)) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch,
                                "TypeMismatch",
                                path + ".init",
                                "Initializer type mismatch for variable '" + node.name + "'",
                                std::string(type_to_string(canon_var_type)),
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
                            scopes_.back().emplace(node.name, canon_var_type);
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
                    } else if (is_borrow_kind(var_ty->kind) ||
                               contains_slice_type_canonical(*var_ty)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "EscapingBorrow",
                            path + ".name",
                            "Cannot rebind scoped borrow/slice variable '" + node.name +
                                "' via assignment",
                            "non-borrow assignable variable",
                            std::string(type_to_string(*var_ty))));
                    } else if (is_global_binding(node.name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "CannotAssignGlobal",
                            path + ".name",
                            "Cannot reassign module global '" + node.name +
                                "' directly; use with_lock or atomic operations",
                            "local variable",
                            node.name));
                    } else if (val_ty.has_value() && !types_assignable(*val_ty, *var_ty)) {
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

                    push_scope();
                    for (size_t i = 0; i < node.then_body.size(); ++i) {
                        check_stmt(node.then_body[i],
                                   path + ".then_body[" + std::to_string(i) + "]",
                                   depth + 1,
                                   fn,
                                   allowed_effects);
                    }
                    pop_scope();

                    push_scope();
                    for (size_t i = 0; i < node.else_body.size(); ++i) {
                        check_stmt(node.else_body[i],
                                   path + ".else_body[" + std::to_string(i) + "]",
                                   depth + 1,
                                   fn,
                                   allowed_effects);
                    }
                    pop_scope();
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

                    push_scope();
                    for (size_t j = 0; j < node.body.size(); ++j) {
                        check_stmt(node.body[j],
                                   path + ".body[" + std::to_string(j) + "]",
                                   depth + 1,
                                   fn,
                                   allowed_effects);
                    }
                    pop_scope();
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
                            const TelosType canon_ret = canonicalize_local_type(fn.ret_type);
                            if (val_ty.has_value() && !types_assignable(*val_ty, canon_ret)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".value",
                                    "Return value type does not match function '" + fn.name +
                                        "' return type",
                                    std::string(type_to_string(canon_ret)),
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
                        while ((struct_ty->kind == TypeKind::Own || struct_ty->kind == TypeKind::Box) &&
                               struct_ty->elem) {
                            struct_ty = struct_ty->elem.get();
                        }
                        if (struct_ty->kind != TypeKind::Struct) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "Cannot mutate field '" + node.field_name + "' on variable '" +
                                    node.var_name + "' of type '" + type_to_string(*var_ty) + "'",
                                "struct | own<struct> | box<struct> | mut_ref<struct>",
                                type_to_string(*var_ty)));
                        } else {
                            const bool guard_authorized =
                                is_lock_guard_var(node.var_name) &&
                                (allowed_effects & EffectBits::Lock) != 0;
                            if (is_mut_borrow && !guard_authorized &&
                                (allowed_effects & EffectBits::WriteMem) == 0) {
                                diags_.push_back(make_diag(
                                    ErrorCode::DomainValidationFailed, "MissingEffect", path,
                                    "Mutating field '" + node.field_name + "' through mut_ref '" +
                                        node.var_name + "' requires effect 'write_mem'",
                                    "write_mem", format_effects(allowed_effects)));
                            }
                            const auto sit = canonical_structs_.find(struct_ty->name);
                            if (sit == canonical_structs_.end()) {
                                emit_unknown_type_diag(struct_ty->name, path + ".var_name",
                                                       "struct", struct_name_vocab_);
                            } else {
                                const FieldDecl* found_field = nullptr;
                                std::vector<std::string_view> field_vocab;
                                field_vocab.reserve(sit->second.fields.size());
                                for (const auto& f : sit->second.fields) {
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
                    } else if ((var_ty->kind != TypeKind::MutRef && var_ty->kind != TypeKind::Box) ||
                               !var_ty->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                            "Deref assignment requires 'mut_ref<T>' or 'box<T>' variable",
                            "mut_ref<T> | box<T>", type_to_string(*var_ty)));
                    } else {
                        const bool is_mut_ref = (var_ty->kind == TypeKind::MutRef);
                        const bool guard_authorized =
                            is_lock_guard_var(node.var_name) &&
                            (allowed_effects & EffectBits::Lock) != 0;
                        if (is_mut_ref && !guard_authorized &&
                            (allowed_effects & EffectBits::WriteMem) == 0) {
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
                            const auto eit = canonical_enums_.find(sc_ty->name);
                            if (eit == canonical_enums_.end()) {
                                emit_unknown_type_diag(sc_ty->name, path + ".scrutinee", "enum",
                                                       enum_name_vocab_);
                            } else {
                                scrutinee_valid = true;
                                scrutinee_desc = "enum:" + sc_ty->name;
                                for (const auto& v : eit->second.variants) {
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

                        push_scope();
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
                        pop_scope();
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
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    const auto idx_ty =
                        check_expr(node.index, path + ".index", depth + 1, allowed_effects);
                    const auto val_ty =
                        check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "slice_set on undeclared variable '" + node.var_name + "'",
                            "declared mut_slice or buf variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                    } else {
                        const TelosType* elem_ty = nullptr;
                        bool requires_write_mem = false;
                        if (var_ty->kind == TypeKind::MutSlice && var_ty->elem) {
                            elem_ty = var_ty->elem.get();
                            requires_write_mem = true;
                        } else if ((var_ty->kind == TypeKind::Buf || var_ty->kind == TypeKind::StackBuf) && var_ty->elem) {
                            elem_ty = var_ty->elem.get();
                        } else if (var_ty->kind == TypeKind::Own && var_ty->elem &&
                                   (var_ty->elem->kind == TypeKind::Buf || var_ty->elem->kind == TypeKind::StackBuf) &&
                                   var_ty->elem->elem) {
                            elem_ty = var_ty->elem->elem.get();
                        } else if (var_ty->kind == TypeKind::MutRef && var_ty->elem &&
                                   (var_ty->elem->kind == TypeKind::Buf || var_ty->elem->kind == TypeKind::StackBuf) &&
                                   var_ty->elem->elem) {
                            elem_ty = var_ty->elem->elem.get();
                            requires_write_mem = true;
                        } else {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "slice_set requires 'mut_slice<T>', 'buf<T>', or 'stack_buf<T,N>' variable",
                                "mut_slice<T> | buf<T> | stack_buf<T,N>", type_to_string(*var_ty)));
                        }
                        const bool guard_authorized =
                            is_lock_guard_var(node.var_name) &&
                            ((allowed_effects & EffectBits::Lock) != 0);
                        if (requires_write_mem && !guard_authorized &&
                            (allowed_effects & EffectBits::WriteMem) == 0) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "MissingEffect", path,
                                "slice_set through mut_slice/mut_ref '" + node.var_name +
                                    "' requires effect 'write_mem'",
                                "write_mem", format_effects(allowed_effects)));
                        }
                        if (elem_ty != nullptr && val_ty.has_value() && *val_ty != *elem_ty) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "slice_set value type does not match element type",
                                type_to_string(*elem_ty), type_to_string(*val_ty)));
                        }
                    }
                    if (idx_ty.has_value() && !is_signed_int(idx_ty->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".index",
                            "slice_set index must have type 'i32' or 'i64'",
                            "i32 | i64", type_to_string(*idx_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "arena_reset on undeclared variable '" + node.var_name + "'",
                            "declared arena or mut_ref<arena> variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                    } else {
                        const TelosType* u = &(*var_ty);
                        bool requires_write_mem = false;
                        while ((u->kind == TypeKind::Own || u->kind == TypeKind::MutRef) && u->elem) {
                            if (u->kind == TypeKind::MutRef) requires_write_mem = true;
                            u = u->elem.get();
                        }
                        if (u->kind != TypeKind::Arena) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "arena_reset requires 'arena', 'own<arena>', or 'mut_ref<arena>' variable",
                                "arena | mut_ref<arena>", type_to_string(*var_ty)));
                        }
                        const bool guard_authorized =
                            is_lock_guard_var(node.var_name) &&
                            ((allowed_effects & EffectBits::Lock) != 0);
                        if (requires_write_mem && !guard_authorized &&
                            (allowed_effects & EffectBits::WriteMem) == 0) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "EffectViolation", path,
                                "arena_reset through mut_ref<arena> requires 'write_mem' effect",
                                "effects include write_mem", "missing write_mem"));
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    if (node.value_type.kind != TypeKind::U32 &&
                        node.value_type.kind != TypeKind::U64) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".value_type",
                            "slice_store_le value_type must be 'u32' or 'u64'",
                            "u32 | u64", type_to_string(node.value_type)));
                    }
                    const auto ofs_ty =
                        check_expr(node.offset, path + ".offset", depth + 1, allowed_effects);
                    const auto val_ty =
                        check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "slice_store_le on undeclared variable '" + node.var_name + "'",
                            "declared mut_slice<u8> or buf<u8> variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                    } else {
                        const TelosType* elem_ty = nullptr;
                        bool requires_write_mem = false;
                        if (var_ty->kind == TypeKind::MutSlice && var_ty->elem) {
                            elem_ty = var_ty->elem.get();
                            requires_write_mem = true;
                        } else if ((var_ty->kind == TypeKind::Buf || var_ty->kind == TypeKind::StackBuf) && var_ty->elem) {
                            elem_ty = var_ty->elem.get();
                        } else if (var_ty->kind == TypeKind::Own && var_ty->elem &&
                                   (var_ty->elem->kind == TypeKind::Buf || var_ty->elem->kind == TypeKind::StackBuf) &&
                                   var_ty->elem->elem) {
                            elem_ty = var_ty->elem->elem.get();
                        } else if (var_ty->kind == TypeKind::MutRef && var_ty->elem &&
                                   (var_ty->elem->kind == TypeKind::Buf || var_ty->elem->kind == TypeKind::StackBuf) &&
                                   var_ty->elem->elem) {
                            elem_ty = var_ty->elem->elem.get();
                            requires_write_mem = true;
                        } else {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "slice_store_le requires 'mut_slice<u8>', 'buf<u8>', or 'stack_buf<u8,N>' variable",
                                "mut_slice<u8> | buf<u8> | stack_buf<u8,N>", type_to_string(*var_ty)));
                        }
                        if (elem_ty != nullptr && elem_ty->kind != TypeKind::U8) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "slice_store_le requires u8 element type",
                                "mut_slice<u8> | buf<u8>", type_to_string(*var_ty)));
                        }
                        const bool guard_authorized =
                            is_lock_guard_var(node.var_name) &&
                            ((allowed_effects & EffectBits::Lock) != 0);
                        if (requires_write_mem && !guard_authorized &&
                            (allowed_effects & EffectBits::WriteMem) == 0) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "MissingEffect", path,
                                "slice_store_le through mut_slice/mut_ref '" + node.var_name +
                                    "' requires effect 'write_mem'",
                                "write_mem", format_effects(allowed_effects)));
                        }
                        if (val_ty.has_value() && *val_ty != node.value_type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "slice_store_le value type does not match target type",
                                type_to_string(node.value_type), type_to_string(*val_ty)));
                        }
                    }
                    if (ofs_ty.has_value() && !is_signed_int(ofs_ty->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".offset",
                            "slice_store_le offset must have type 'i32' or 'i64'",
                            "i32 | i64", type_to_string(*ofs_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    const uint32_t req_effects = EffectBits::ReadMem | EffectBits::WriteMem;
                    const uint32_t missing_effects = req_effects & ~allowed_effects;
                    if (missing_effects != 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EffectViolation", path,
                            "slice_copy requires effect(s) [" + format_effects(missing_effects) +
                                "] not permitted by caller effects [" +
                                format_effects(allowed_effects) + "]",
                            "read_mem, write_mem", format_effects(allowed_effects)));
                    }
                    const auto dst_ty = check_expr(
                        node.dst, path + ".dst", depth + 1, allowed_effects,
                        /*allow_buf_as_slice=*/true);
                    const auto dst_ofs_ty =
                        check_expr(node.dst_ofs, path + ".dst_ofs", depth + 1, allowed_effects);
                    const auto src_ty = check_expr(
                        node.src, path + ".src", depth + 1, allowed_effects,
                        /*allow_buf_as_slice=*/true);
                    const auto src_ofs_ty =
                        check_expr(node.src_ofs, path + ".src_ofs", depth + 1, allowed_effects);
                    const auto len_ty =
                        check_expr(node.len, path + ".len", depth + 1, allowed_effects);
                    if (dst_ty.has_value() &&
                        !(dst_ty->kind == TypeKind::MutSlice && dst_ty->elem &&
                          dst_ty->elem->kind == TypeKind::U8)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".dst",
                            "slice_copy dst must have type 'mut_slice<u8>'",
                            "mut_slice<u8>", type_to_string(*dst_ty)));
                    }
                    if (src_ty.has_value() &&
                        !((src_ty->kind == TypeKind::Slice || src_ty->kind == TypeKind::MutSlice) &&
                          src_ty->elem && src_ty->elem->kind == TypeKind::U8)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".src",
                            "slice_copy src must have type 'slice<u8>' or 'mut_slice<u8>'",
                            "slice<u8> | mut_slice<u8>", type_to_string(*src_ty)));
                    }
                    if (dst_ofs_ty.has_value() && dst_ofs_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".dst_ofs",
                            "slice_copy dst_ofs must have type 'i64'",
                            "i64", type_to_string(*dst_ofs_ty)));
                    }
                    if (src_ofs_ty.has_value() && src_ofs_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".src_ofs",
                            "slice_copy src_ofs must have type 'i64'",
                            "i64", type_to_string(*src_ofs_ty)));
                    }
                    if (len_ty.has_value() && len_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".len",
                            "slice_copy len must have type 'i64'",
                            "i64", type_to_string(*len_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "atomic_store requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    if (node.order == MemoryOrder::Acquire || node.order == MemoryOrder::AcqRel) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidMemoryOrder", path + ".order",
                            "atomic_store cannot use acquire or acq_rel memory ordering",
                            "relaxed | release | seq_cst",
                            std::string(memory_order_to_string(node.order))));
                    }
                    const auto tgt_ty =
                        check_expr(node.target, path + ".target", depth + 1, allowed_effects);
                    const auto val_ty =
                        check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    if (tgt_ty.has_value()) {
                        const TelosType* unwrapped = &(*tgt_ty);
                        if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own) &&
                            unwrapped->elem) {
                            unwrapped = unwrapped->elem.get();
                        }
                        if (unwrapped->kind != TypeKind::Atomic || !unwrapped->elem) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".target",
                                "atomic_store target must be 'atomic<T>' or 'ref<atomic<T>>'",
                                "atomic<T> | ref<atomic<T>>", type_to_string(*tgt_ty)));
                        } else if (val_ty.has_value() && *val_ty != *unwrapped->elem) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "atomic_store value type does not match atomic element type",
                                type_to_string(*unwrapped->elem), type_to_string(*val_ty)));
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "with_lock requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    const auto mtx_ty =
                        check_expr(node.mutex_expr, path + ".mutex_expr", depth + 1, allowed_effects);
                    std::optional<TelosType> inner_ty;
                    if (mtx_ty.has_value()) {
                        const TelosType* unwrapped = &(*mtx_ty);
                        while ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own ||
                                unwrapped->kind == TypeKind::Arc) &&
                               unwrapped->elem) {
                            unwrapped = unwrapped->elem.get();
                        }
                        if (unwrapped->kind != TypeKind::Mutex || !unwrapped->elem) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".mutex_expr",
                                "with_lock target must have type 'mutex<T>', 'ref<mutex<T>>', or 'arc<mutex<T>>'",
                                "mutex<T> | ref<mutex<T>> | arc<mutex<T>>", type_to_string(*mtx_ty)));
                        } else {
                            inner_ty = *unwrapped->elem;
                        }
                    }
                    if (node.guard_name.empty()) {
                        diags_.push_back(make_diag(
                            ErrorCode::MissingRequiredAttr, "EmptyVariableName", path + ".guard_name",
                            "with_lock guard_name must not be empty", "non-empty identifier", ""));
                    } else if (!is_valid_identifier(node.guard_name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidIdentifier", path + ".guard_name",
                            "with_lock guard_name '" + node.guard_name + "' is not a valid identifier",
                            "[A-Za-z_][A-Za-z0-9_]*", node.guard_name));
                    }
                    push_scope();
                    if (inner_ty.has_value() && !node.guard_name.empty() &&
                        is_valid_identifier(node.guard_name)) {
                        scopes_.back().emplace(node.guard_name, TelosType::make_mut_ref(*inner_ty));
                        lock_guard_scopes_.back().insert(node.guard_name);
                    }
                    for (size_t k = 0; k < node.body.size(); ++k) {
                        check_stmt(node.body[k],
                                   path + ".body[" + std::to_string(k) + "]",
                                   depth + 1, fn, allowed_effects);
                    }
                    pop_scope();
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "condvar_wait requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    const auto cv_ty = check_expr(node.condvar, path + ".condvar", depth + 1, allowed_effects);
                    if (cv_ty.has_value()) {
                        const TelosType* u = &(*cv_ty);
                        while ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own || u->kind == TypeKind::Arc) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind != TypeKind::CondVar) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".condvar",
                                "condvar_wait condvar target must have type 'condvar', 'ref<condvar>', or 'arc<condvar>'",
                                "condvar", type_to_string(*cv_ty)));
                        }
                    }
                    const auto mtx_ty = check_expr(node.mutex, path + ".mutex", depth + 1, allowed_effects);
                    if (mtx_ty.has_value()) {
                        const TelosType* u = &(*mtx_ty);
                        while ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own || u->kind == TypeKind::Arc) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind != TypeKind::Mutex) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".mutex",
                                "condvar_wait mutex target must have type 'mutex<T>', 'ref<mutex<T>>', or 'arc<mutex<T>>'",
                                "mutex<T>", type_to_string(*mtx_ty)));
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "condvar_notify requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    const auto cv_ty = check_expr(node.condvar, path + ".condvar", depth + 1, allowed_effects);
                    if (cv_ty.has_value()) {
                        const TelosType* u = &(*cv_ty);
                        while ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own || u->kind == TypeKind::Arc) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind != TypeKind::CondVar) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".condvar",
                                "condvar_notify target must have type 'condvar', 'ref<condvar>', or 'arc<condvar>'",
                                "condvar", type_to_string(*cv_ty)));
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    constexpr bool is_write = std::is_same_v<T, Stmt::WithWriteLock>;
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            std::string(is_write ? "with_write_lock" : "with_read_lock") + " requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    const auto rw_ty = check_expr(node.rwlock_expr, path + ".rwlock_expr", depth + 1, allowed_effects);
                    std::optional<TelosType> inner_ty;
                    if (rw_ty.has_value()) {
                        const TelosType* u = &(*rw_ty);
                        while ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own || u->kind == TypeKind::Arc) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind != TypeKind::RwLock || !u->elem) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".rwlock_expr",
                                "with_read_lock/with_write_lock target must have type 'rwlock<T>'",
                                "rwlock<T>", type_to_string(*rw_ty)));
                        } else {
                            inner_ty = *u->elem;
                        }
                    }
                    if (node.guard_name.empty() || !is_valid_identifier(node.guard_name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidIdentifier", path + ".guard_name",
                            "rwlock guard_name must be a valid identifier", "[A-Za-z_][A-Za-z0-9_]*", node.guard_name));
                    }
                    push_scope();
                    if (inner_ty.has_value() && !node.guard_name.empty() && is_valid_identifier(node.guard_name)) {
                        scopes_.back().emplace(
                            node.guard_name,
                            is_write ? TelosType::make_mut_ref(*inner_ty) : TelosType::make_ref(*inner_ty));
                        lock_guard_scopes_.back().insert(node.guard_name);
                    }
                    for (size_t k = 0; k < node.body.size(); ++k) {
                        check_stmt(node.body[k], path + ".body[" + std::to_string(k) + "]", depth + 1, fn, allowed_effects);
                    }
                    pop_scope();
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    if ((allowed_effects & EffectBits::WriteMem) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "vec_set requires effect 'write_mem'", "write_mem", format_effects(allowed_effects)));
                    }
                    const auto v_ty = check_expr(node.vec, path + ".vec", depth + 1, allowed_effects);
                    const auto i_ty = check_expr(node.index, path + ".index", depth + 1, allowed_effects);
                    const auto x_ty = check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    if (i_ty.has_value() && i_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".index",
                            "vec_set index must be 'i64'", "i64", type_to_string(*i_ty)));
                    }
                    if (v_ty.has_value()) {
                        const TelosType* u = &(*v_ty);
                        if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                        if (u->kind != TypeKind::Vec || !u->elem) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                                "vec_set target must be 'vec<T>' or 'mut_ref<vec<T>>'", "vec<T>", type_to_string(*v_ty)));
                        } else if (x_ty.has_value() && !types_assignable(*x_ty, *u->elem)) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "vec_set value type mismatch", type_to_string(*u->elem), type_to_string(*x_ty)));
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    if ((allowed_effects & EffectBits::WriteMem) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "vec_clear requires effect 'write_mem'", "write_mem", format_effects(allowed_effects)));
                    }
                    const auto v_ty = check_expr(node.vec, path + ".vec", depth + 1, allowed_effects);
                    if (v_ty.has_value()) {
                        const TelosType* u = &(*v_ty);
                        if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                        if (u->kind != TypeKind::Vec || !u->elem) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                                "vec_clear target must be 'vec<T>' or 'mut_ref<vec<T>>'", "vec<T>", type_to_string(*v_ty)));
                        }
                    }
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    if ((allowed_effects & (EffectBits::WriteMem | EffectBits::Ffi)) !=
                        (EffectBits::WriteMem | EffectBits::Ffi)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "os_errno_set requires effects 'write_mem' and 'ffi'", "write_mem, ffi",
                            format_effects(allowed_effects)));
                    }
                    const auto val_ty = check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    if (val_ty.has_value() && val_ty->kind != TypeKind::I32) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                            "os_errno_set value must be 'i32'", "i32", type_to_string(*val_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                    if ((allowed_effects & EffectBits::Thread) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "thread_yield requires effect 'thread'", "thread", format_effects(allowed_effects)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    if ((allowed_effects & (EffectBits::Alloc | EffectBits::Ffi)) !=
                        (EffectBits::Alloc | EffectBits::Ffi)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "aligned_free_bytes requires effects 'alloc' and 'ffi'", "alloc, ffi",
                            format_effects(allowed_effects)));
                    }
                    const auto ptr_ty = check_expr(node.ptr, path + ".ptr", depth + 1, allowed_effects);
                    if (ptr_ty.has_value() && ptr_ty->kind != TypeKind::Handle) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".ptr",
                            "aligned_free_bytes requires handle<Tag>", "handle<Tag>", type_to_string(*ptr_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    if ((allowed_effects & EffectBits::WriteMem) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "slice_fill requires effect 'write_mem'", "write_mem", format_effects(allowed_effects)));
                    }
                    const auto dst_ty = check_expr(node.dst, path + ".dst", depth + 1, allowed_effects,
                                                   /*allow_buf_as_slice=*/true);
                    const auto val_ty = check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    if (dst_ty.has_value() &&
                        !(dst_ty->kind == TypeKind::MutSlice && dst_ty->elem && dst_ty->elem->kind == TypeKind::U8)) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".dst",
                            "slice_fill dst must have type 'mut_slice<u8>'", "mut_slice<u8>", type_to_string(*dst_ty)));
                    }
                    if (val_ty.has_value() && val_ty->kind != TypeKind::U8) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                            "slice_fill value must have type 'u8'", "u8", type_to_string(*val_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    if ((allowed_effects & EffectBits::WriteMem) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "vec_truncate requires effect 'write_mem'", "write_mem", format_effects(allowed_effects)));
                    }
                    const auto v_ty = check_expr(node.vec, path + ".vec", depth + 1, allowed_effects);
                    const auto n_ty = check_expr(node.new_len, path + ".new_len", depth + 1, allowed_effects);
                    if (v_ty.has_value()) {
                        const TelosType* u = &(*v_ty);
                        if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                        if (u->kind != TypeKind::Vec || !u->elem) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                                "vec_truncate target must be 'vec<T>' or 'mut_ref<vec<T>>'", "vec<T>", type_to_string(*v_ty)));
                        }
                    }
                    if (n_ty.has_value() && n_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".new_len",
                            "vec_truncate new_len must be 'i64'", "i64", type_to_string(*n_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe> ||
                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                    constexpr bool is_u16 = std::is_same_v<T, Stmt::SliceStoreU16>;
                    const TelosType expected_val_ty = is_u16 ? TelosType{TypeKind::U32} : [&]() {
                        if constexpr (!is_u16) return node.value_type;
                        else return TelosType{TypeKind::U32};
                    }();
                    if constexpr (!is_u16) {
                        if (node.value_type.kind != TypeKind::U32 && node.value_type.kind != TypeKind::U64) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value_type",
                                "slice_store_be value_type must be 'u32' or 'u64'", "u32 | u64",
                                type_to_string(node.value_type)));
                        }
                    }
                    const auto var_ty = lookup_var(node.var_name);
                    const auto ofs_ty = check_expr(node.offset, path + ".offset", depth + 1, allowed_effects);
                    const auto val_ty = check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "Undeclared variable '" + node.var_name + "' in slice_store", "declared variable",
                            node.var_name, rank_visible_var_candidates(node.var_name)));
                    } else {
                        const TelosType* elem_ty = nullptr;
                        bool requires_write_mem = false;
                        if (var_ty->kind == TypeKind::MutSlice && var_ty->elem) {
                            elem_ty = var_ty->elem.get();
                            requires_write_mem = true;
                        } else if ((var_ty->kind == TypeKind::Buf || var_ty->kind == TypeKind::StackBuf) && var_ty->elem) {
                            elem_ty = var_ty->elem.get();
                        } else if (var_ty->kind == TypeKind::Own && var_ty->elem &&
                                   (var_ty->elem->kind == TypeKind::Buf || var_ty->elem->kind == TypeKind::StackBuf) &&
                                   var_ty->elem->elem) {
                            elem_ty = var_ty->elem->elem.get();
                        } else if (var_ty->kind == TypeKind::MutRef && var_ty->elem &&
                                   (var_ty->elem->kind == TypeKind::Buf || var_ty->elem->kind == TypeKind::StackBuf) &&
                                   var_ty->elem->elem) {
                            elem_ty = var_ty->elem->elem.get();
                            requires_write_mem = true;
                        } else {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "slice_store requires 'mut_slice<u8>', 'buf<u8>', or 'stack_buf<u8,N>' variable",
                                "mut_slice<u8> | buf<u8> | stack_buf<u8,N>", type_to_string(*var_ty)));
                        }
                        if (elem_ty != nullptr && elem_ty->kind != TypeKind::U8) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "slice_store requires u8 element type", "mut_slice<u8> | buf<u8>",
                                type_to_string(*var_ty)));
                        }
                        const bool guard_authorized =
                            is_lock_guard_var(node.var_name) && ((allowed_effects & EffectBits::Lock) != 0);
                        if (requires_write_mem && !guard_authorized &&
                            (allowed_effects & EffectBits::WriteMem) == 0) {
                            diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                                "slice_store through mut_slice/mut_ref '" + node.var_name +
                                    "' requires effect 'write_mem'",
                                "write_mem", format_effects(allowed_effects)));
                        }
                        if (val_ty.has_value() && *val_ty != expected_val_ty) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "slice_store value type does not match expected type",
                                type_to_string(expected_val_ty), type_to_string(*val_ty)));
                        }
                    }
                    if (ofs_ty.has_value() && !is_signed_int(ofs_ty->kind)) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".offset",
                            "slice_store offset must have type 'i32' or 'i64'", "i32 | i64",
                            type_to_string(*ofs_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    if ((allowed_effects & EffectBits::Thread) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "thread_sleep_ns requires effect 'thread'", "thread", format_effects(allowed_effects)));
                    }
                    const auto ns_ty = check_expr(node.ns, path + ".ns", depth + 1, allowed_effects);
                    if (ns_ty.has_value() && ns_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".ns",
                            "thread_sleep_ns duration must have type 'i64'", "i64", type_to_string(*ns_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr>) {
                    if ((allowed_effects & (EffectBits::Ffi | EffectBits::WriteMem)) !=
                        (EffectBits::Ffi | EffectBits::WriteMem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "raw_ptr_store_ptr requires effects 'ffi' and 'write_mem'", "ffi, write_mem",
                            format_effects(allowed_effects)));
                    }
                    const auto p_ty = check_expr(node.ptr, path + ".ptr", depth + 1, allowed_effects);
                    if (p_ty.has_value() && p_ty->kind != TypeKind::Handle) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".ptr",
                            "raw_ptr_store_ptr ptr must be 'handle<Tag>'", "handle<Tag>", type_to_string(*p_ty)));
                    }
                    const auto v_ty = check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    if (v_ty.has_value() && v_ty->kind != TypeKind::Handle) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                            "raw_ptr_store_ptr value must be 'handle<Tag>'", "handle<Tag>", type_to_string(*v_ty)));
                    }
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    if ((allowed_effects & (EffectBits::Ffi | EffectBits::WriteMem)) !=
                        (EffectBits::Ffi | EffectBits::WriteMem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "raw_ptr_store_scalar requires effects 'ffi' and 'write_mem'", "ffi, write_mem",
                            format_effects(allowed_effects)));
                    }
                    if (node.value_type.kind != TypeKind::U32 && node.value_type.kind != TypeKind::U64) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value_type",
                            "raw_ptr_store_scalar value_type must be 'u32' or 'u64'", "u32 | u64",
                            type_to_string(node.value_type)));
                    }
                    const auto p_ty = check_expr(node.ptr, path + ".ptr", depth + 1, allowed_effects);
                    if (p_ty.has_value() && p_ty->kind != TypeKind::Handle) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".ptr",
                            "raw_ptr_store_scalar ptr must be 'handle<Tag>'", "handle<Tag>", type_to_string(*p_ty)));
                    }
                    const auto v_ty = check_expr(node.value, path + ".value", depth + 1, allowed_effects);
                    if (v_ty.has_value() && *v_ty != node.value_type) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                            "raw_ptr_store_scalar value does not match value_type",
                            type_to_string(node.value_type), type_to_string(*v_ty)));
                    }
                }
            },
            stmt.node);
    }

    std::optional<TelosType> check_expr(const Expr& expr,
                                        const std::string& path,
                                        uint32_t depth,
                                        uint32_t allowed_effects,
                                        bool allow_buf_as_slice = false) {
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
                        const bool is_qual = (node.name.find("::") != std::string::npos);
                        const bool bad_qual = is_qual && !split_qualified_name(node.name).has_value();
                        diags_.push_back(make_diag(
                            bad_qual ? ErrorCode::DomainValidationFailed : ErrorCode::UnboundVariable,
                            bad_qual ? "InvalidQualifiedName"
                                     : (is_qual ? "UnknownImportedSymbol" : "UnknownVariable"),
                            path + ".name",
                            "Reference to undeclared variable '" + node.name + "'",
                            "declared variable",
                            node.name,
                            bad_qual ? std::vector<std::string>{}
                                     : rank_visible_var_candidates(node.name)));
                        return std::nullopt;
                    }
                    if (imported_private_globals_.contains(node.name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "VisibilityViolation", path + ".name",
                            "Cannot reference private imported global '" + node.name + "'",
                            "public global", node.name));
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
                            if (!is_signed_int(op_ty->kind) && !is_float_type(op_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".operand",
                                    "Unary 'neg' requires signed integer or float operand (i32, i64, f32, f64)",
                                    "i32 | i64 | f32 | f64",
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
                        case UnaryOp::BitNot:
                            if (!is_int_arith(op_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".operand",
                                    "Unary 'bit_not' (~) requires integer operand (i32, i64, u32, u64)",
                                    "i32 | i64 | u32 | u64",
                                    std::string(type_to_string(*op_ty))));
                                return std::nullopt;
                            }
                            return *op_ty;
                        case UnaryOp::BitCtz:
                        case UnaryOp::BitClz:
                        case UnaryOp::BitPopcnt:
                        case UnaryOp::BitBswap:
                            if (op_ty->kind != TypeKind::U32 && op_ty->kind != TypeKind::U64) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".operand",
                                    "Bit intrinsic '" + std::string(unary_op_to_string(node.op)) +
                                        "' requires unsigned integer operand (u32, u64)",
                                    "u32 | u64",
                                    std::string(type_to_string(*op_ty))));
                                return std::nullopt;
                            }
                            return *op_ty;
                    }
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownOp,
                        "UnknownUnaryOp",
                        path + ".op",
                        "Invalid unary operator enum value",
                        "neg | not | bit_not",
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
                        if ((node.op == BinaryOp::Div || node.op == BinaryOp::Rem) && node.rhs) {
                            const auto* i32_lit = std::get_if<Expr::LitI32>(&node.rhs->node);
                            const auto* i64_lit = std::get_if<Expr::LitI64>(&node.rhs->node);
                            const auto* u32_lit = std::get_if<Expr::LitU32>(&node.rhs->node);
                            const auto* u64_lit = std::get_if<Expr::LitU64>(&node.rhs->node);
                            if ((i32_lit != nullptr && i32_lit->value == 0) ||
                                (i64_lit != nullptr && i64_lit->value == 0) ||
                                (u32_lit != nullptr && u32_lit->value == 0) ||
                                (u64_lit != nullptr && u64_lit->value == 0)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::DomainValidationFailed,
                                    "StaticDivByZero",
                                    path,
                                    "Static division/remainder by zero literal",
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
                            if (!is_numeric_arith(lhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".lhs",
                                    "Arithmetic operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires numeric operands (i32, i64, u32, u64, f32, f64)",
                                    "i32 | i64 | u32 | u64 | f32 | f64",
                                    std::string(type_to_string(*lhs_ty))));
                                ok = false;
                            }
                            if (!is_numeric_arith(rhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Arithmetic operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires numeric operands (i32, i64, u32, u64, f32, f64)",
                                    "i32 | i64 | u32 | u64 | f32 | f64",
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
                        case BinaryOp::Rem:
                        case BinaryOp::BitAnd:
                        case BinaryOp::BitOr:
                        case BinaryOp::BitXor:
                        case BinaryOp::Shl:
                        case BinaryOp::Shr: {
                            bool ok = true;
                            if (!is_int_arith(lhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".lhs",
                                    "Integer operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires integer operands (i32, i64, u32, u64)",
                                    "i32 | i64 | u32 | u64",
                                    std::string(type_to_string(*lhs_ty))));
                                ok = false;
                            }
                            if (!is_int_arith(rhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Integer operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires integer operands (i32, i64, u32, u64)",
                                    "i32 | i64 | u32 | u64",
                                    std::string(type_to_string(*rhs_ty))));
                                ok = false;
                            } else if (ok && *lhs_ty != *rhs_ty) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Integer operator operands must have matching types",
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
                            if (!is_numeric_arith(lhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".lhs",
                                    "Relational operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires numeric operands (i32, i64, u32, u64, f32, f64)",
                                    "i32 | i64 | u32 | u64 | f32 | f64",
                                    std::string(type_to_string(*lhs_ty))));
                                ok = false;
                            }
                            if (!is_numeric_arith(rhs_ty->kind)) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch,
                                    "TypeMismatch",
                                    path + ".rhs",
                                    "Relational operator '" +
                                        std::string(binary_op_to_string(node.op)) +
                                        "' requires numeric operands (i32, i64, u32, u64, f32, f64)",
                                    "i32 | i64 | u32 | u64 | f32 | f64",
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
                                        "' requires scalar type (bool, u8, i32, i64, u32, u64, f32, or f64)",
                                    "bool | u8 | i32 | i64 | u32 | u64 | f32 | f64",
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
                                        "' requires scalar type (bool, u8, i32, i64, u32, u64, f32, or f64)",
                                    "bool | u8 | i32 | i64 | u32 | u64 | f32 | f64",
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
                            allowed_effects,
                            /*allow_buf_as_slice=*/true));
                    }

                    const auto sym_it = symbols_.find(node.callee_id);
                    if (sym_it == symbols_.end()) {
                        const bool is_qual = (node.callee_id.find("::") != std::string::npos);
                        const bool bad_qual = is_qual && !split_qualified_name(node.callee_id).has_value();
                        diags_.push_back(make_diag(
                            bad_qual ? ErrorCode::DomainValidationFailed : ErrorCode::UnknownOp,
                            bad_qual ? "InvalidQualifiedName"
                                     : (is_qual ? "UnknownImportedSymbol" : "UnknownCallee"),
                            path + ".callee_id",
                            "Call to undeclared symbol '" + node.callee_id + "'",
                            "declared function or extern symbol id",
                            node.callee_id,
                            bad_qual ? std::vector<std::string>{}
                                     : dendron::synth::rank_candidates(node.callee_id, symbol_id_vocab_, 5)));
                        return std::nullopt;
                    }

                    const SymbolInfo& callee = sym_it->second;
                    if (callee.is_imported && callee.visibility != Visibility::Public) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "VisibilityViolation",
                            path + ".callee_id",
                            "Cannot call private imported function '" + node.callee_id + "'",
                            "public function", node.callee_id));
                        return std::nullopt;
                    }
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
                            (callee.is_imported || is_valid_canonical_value_type(callee.params[i].type)) &&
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

                    if (!is_canonical_type_well_formed(callee.ret_type, /*allow_void=*/true)) {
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
                    const auto dit = direct_structs_.find(node.type_name);
                    if (dit == direct_structs_.end()) {
                        emit_unknown_type_diag(node.type_name, path + ".type_name", "struct",
                                               struct_name_vocab_);
                        return std::nullopt;
                    }
                    if (imported_private_structs_.contains(node.type_name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "VisibilityViolation",
                            path + ".type_name",
                            "Cannot construct private imported struct '" + node.type_name + "'",
                            "public struct", node.type_name));
                        return std::nullopt;
                    }
                    const auto sit = canonical_structs_.find(dit->second);
                    if (sit == canonical_structs_.end()) {
                        emit_unknown_type_diag(dit->second, path + ".type_name", "struct",
                                               struct_name_vocab_);
                        return std::nullopt;
                    }
                    const StructDecl& sd = sit->second;
                    if (node.field_values.size() != sd.fields.size()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch, "ArgCountMismatch", path + ".field_values",
                            "Struct '" + node.type_name + "' expects " + std::to_string(sd.fields.size()) +
                                " field value(s), got " + std::to_string(node.field_values.size()),
                            std::to_string(sd.fields.size()),
                            std::to_string(node.field_values.size())));
                    }
                    const bool is_imported_struct = (node.type_name.find("::") != std::string::npos);
                    const size_t n = std::min(node.field_values.size(), sd.fields.size());
                    for (size_t i = 0; i < n; ++i) {
                        if (val_types[i].has_value() &&
                            (is_imported_struct || is_valid_canonical_value_type(sd.fields[i].type)) &&
                            *val_types[i] != sd.fields[i].type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch",
                                path + ".field_values[" + std::to_string(i) + "]",
                                "Field '" + sd.fields[i].name + "' initializer type mismatch",
                                type_to_string(sd.fields[i].type),
                                type_to_string(*val_types[i])));
                        }
                    }
                    return TelosType::make_struct(dit->second);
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
                            unwrapped->kind == TypeKind::Box ||
                            unwrapped->kind == TypeKind::Ref ||
                            unwrapped->kind == TypeKind::MutRef) &&
                           unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind != TypeKind::Struct) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".base",
                            "FieldGet base must be a struct (or own/box/ref/mut_ref to struct)",
                            "struct | own<struct> | box<struct> | ref<struct> | mut_ref<struct>",
                            type_to_string(*base_ty)));
                        return std::nullopt;
                    }
                    const auto sit = canonical_structs_.find(unwrapped->name);
                    if (sit == canonical_structs_.end()) {
                        emit_unknown_type_diag(unwrapped->name, path + ".base", "struct",
                                               struct_name_vocab_);
                        return std::nullopt;
                    }
                    std::vector<std::string_view> field_vocab;
                    field_vocab.reserve(sit->second.fields.size());
                    for (const auto& f : sit->second.fields) {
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
                    const auto dit = direct_enums_.find(node.enum_name);
                    if (dit == direct_enums_.end()) {
                        emit_unknown_type_diag(node.enum_name, path + ".enum_name", "enum",
                                               enum_name_vocab_);
                        return std::nullopt;
                    }
                    if (imported_private_enums_.contains(node.enum_name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "VisibilityViolation",
                            path + ".enum_name",
                            "Cannot construct private imported enum '" + node.enum_name + "'",
                            "public enum", node.enum_name));
                        return std::nullopt;
                    }
                    const auto eit = canonical_enums_.find(dit->second);
                    if (eit == canonical_enums_.end()) {
                        emit_unknown_type_diag(dit->second, path + ".enum_name", "enum",
                                               enum_name_vocab_);
                        return std::nullopt;
                    }
                    const VariantDecl* found_var = nullptr;
                    std::vector<std::string_view> var_vocab;
                    var_vocab.reserve(eit->second.variants.size());
                    for (const auto& v : eit->second.variants) {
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
                    return TelosType::make_enum(dit->second);
                } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                    const bool ok_valid =
                        validate_type(node.ok_type, path + ".ok_type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate");
                    const bool err_valid =
                        validate_type(node.err_type, path + ".err_type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate");
                    const TelosType canon_ok = canonicalize_local_type(node.ok_type);
                    const TelosType canon_err = canonicalize_local_type(node.err_type);
                    if (!node.value) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".value",
                            "Ok expression has null value", "non-null Expr", "null"));
                    } else {
                        const auto vty =
                            check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                        if (vty.has_value() && ok_valid && *vty != canon_ok) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "Ok value type does not match declared ok_type",
                                type_to_string(canon_ok), type_to_string(*vty)));
                        }
                    }
                    if (!ok_valid || !err_valid) {
                        return std::nullopt;
                    }
                    return TelosType::make_result(canon_ok, canon_err);
                } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                    const bool ok_valid =
                        validate_type(node.ok_type, path + ".ok_type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate");
                    const bool err_valid =
                        validate_type(node.err_type, path + ".err_type", /*allow_void=*/false,
                                      /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate");
                    const TelosType canon_ok = canonicalize_local_type(node.ok_type);
                    const TelosType canon_err = canonicalize_local_type(node.err_type);
                    if (!node.value) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".value",
                            "Err expression has null value", "non-null Expr", "null"));
                    } else {
                        const auto vty =
                            check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                        if (vty.has_value() && err_valid && *vty != canon_err) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "Err value type does not match declared err_type",
                                type_to_string(canon_err), type_to_string(*vty)));
                        }
                    }
                    if (!ok_valid || !err_valid) {
                        return std::nullopt;
                    }
                    return TelosType::make_result(canon_ok, canon_err);
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (!node.slice) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".slice",
                            "SliceLen expression has null slice", "non-null Expr", "null"));
                        return std::nullopt;
                    }
                    const auto sty = check_expr(*node.slice, path + ".slice", depth + 1,
                                                allowed_effects, /*allow_buf_as_slice=*/true);
                    if (!sty.has_value()) {
                        return std::nullopt;
                    }
                    const TelosType* unwrapped = &(*sty);
                    if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::MutRef ||
                         unwrapped->kind == TypeKind::Own) && unwrapped->elem &&
                        (unwrapped->elem->kind == TypeKind::Buf || unwrapped->elem->kind == TypeKind::StackBuf)) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind != TypeKind::Slice && unwrapped->kind != TypeKind::MutSlice &&
                        unwrapped->kind != TypeKind::Buf && unwrapped->kind != TypeKind::StackBuf) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                            "slice_len requires 'slice<T>', 'mut_slice<T>', 'buf<T>', or 'stack_buf<T,N>' operand",
                            "slice<T> | mut_slice<T> | buf<T> | stack_buf<T,N>", type_to_string(*sty)));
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
                        sty = check_expr(*node.slice, path + ".slice", depth + 1, allowed_effects,
                                         /*allow_buf_as_slice=*/true);
                    }
                    if (!node.index) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".index",
                            "SliceIndex expression has null index", "non-null Expr", "null"));
                    } else {
                        ity = check_expr(*node.index, path + ".index", depth + 1, allowed_effects);
                    }
                    bool ok = true;
                    const TelosType* elem_ty = nullptr;
                    if (sty.has_value()) {
                        const TelosType* unwrapped = &(*sty);
                        if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::MutRef ||
                             unwrapped->kind == TypeKind::Own) && unwrapped->elem &&
                            (unwrapped->elem->kind == TypeKind::Buf || unwrapped->elem->kind == TypeKind::StackBuf)) {
                            unwrapped = unwrapped->elem.get();
                        }
                        if ((unwrapped->kind == TypeKind::Slice || unwrapped->kind == TypeKind::MutSlice ||
                             unwrapped->kind == TypeKind::Buf || unwrapped->kind == TypeKind::StackBuf) && unwrapped->elem) {
                            elem_ty = unwrapped->elem.get();
                        } else {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                                "slice_index requires 'slice<T>', 'mut_slice<T>', 'buf<T>', or 'stack_buf<T,N>' operand",
                                "slice<T> | mut_slice<T> | buf<T> | stack_buf<T,N>", type_to_string(*sty)));
                            ok = false;
                        }
                    }
                    if (ity.has_value() && !is_signed_int(ity->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".index",
                            "slice_index index must have type 'i32' or 'i64'",
                            "i32 | i64", type_to_string(*ity)));
                        ok = false;
                    }
                    if (!ok || elem_ty == nullptr || !ity.has_value()) {
                        return std::nullopt;
                    }
                    return *elem_ty;
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    bool ok = true;
                    if (node.target_type.kind != TypeKind::U32 &&
                        node.target_type.kind != TypeKind::U64) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".target_type",
                            "slice_load_le target_type must be 'u32' or 'u64'",
                            "u32 | u64", type_to_string(node.target_type)));
                        ok = false;
                    }
                    std::optional<TelosType> sty;
                    std::optional<TelosType> oty;
                    if (!node.slice) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".slice",
                            "SliceLoadLe expression has null slice", "non-null Expr", "null"));
                        ok = false;
                    } else {
                        sty = check_expr(*node.slice, path + ".slice", depth + 1, allowed_effects,
                                         /*allow_buf_as_slice=*/true);
                    }
                    if (!node.offset) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".offset",
                            "SliceLoadLe expression has null offset", "non-null Expr", "null"));
                        ok = false;
                    } else {
                        oty = check_expr(*node.offset, path + ".offset", depth + 1, allowed_effects);
                    }
                    const TelosType* elem_ty = nullptr;
                    if (sty.has_value()) {
                        const TelosType* unwrapped = &(*sty);
                        if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::MutRef ||
                             unwrapped->kind == TypeKind::Own) && unwrapped->elem &&
                            (unwrapped->elem->kind == TypeKind::Buf || unwrapped->elem->kind == TypeKind::StackBuf)) {
                            unwrapped = unwrapped->elem.get();
                        }
                        if ((unwrapped->kind == TypeKind::Slice || unwrapped->kind == TypeKind::MutSlice ||
                             unwrapped->kind == TypeKind::Buf || unwrapped->kind == TypeKind::StackBuf) && unwrapped->elem) {
                            elem_ty = unwrapped->elem.get();
                            if (elem_ty->kind != TypeKind::U8) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                                    "slice_load_le requires u8 element type",
                                    "slice<u8> | mut_slice<u8> | buf<u8> | stack_buf<u8,N>", type_to_string(*sty)));
                                ok = false;
                            }
                        } else {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                                "slice_load_le requires 'slice<u8>', 'mut_slice<u8>', 'buf<u8>', or 'stack_buf<u8,N>' operand",
                                "slice<u8> | mut_slice<u8> | buf<u8> | stack_buf<u8,N>", type_to_string(*sty)));
                            ok = false;
                        }
                    }
                    if (oty.has_value() && !is_signed_int(oty->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".offset",
                            "slice_load_le offset must have type 'i32' or 'i64'",
                            "i32 | i64", type_to_string(*oty)));
                        ok = false;
                    }
                    if (!ok || elem_ty == nullptr || !oty.has_value()) {
                        return std::nullopt;
                    }
                    return node.target_type;
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    std::optional<TelosType> sty;
                    std::optional<TelosType> start_ty;
                    std::optional<TelosType> len_ty;
                    if (!node.slice) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".slice",
                            "SubSlice expression has null slice", "non-null Expr", "null"));
                    } else {
                        sty = check_expr(*node.slice, path + ".slice", depth + 1, allowed_effects,
                                         allow_buf_as_slice);
                    }
                    if (!node.start) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".start",
                            "SubSlice expression has null start", "non-null Expr", "null"));
                    } else {
                        start_ty = check_expr(*node.start, path + ".start", depth + 1, allowed_effects);
                    }
                    if (!node.len) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".len",
                            "SubSlice expression has null len", "non-null Expr", "null"));
                    } else {
                        len_ty = check_expr(*node.len, path + ".len", depth + 1, allowed_effects);
                    }
                    bool ok = true;
                    if (sty.has_value() &&
                        !((sty->kind == TypeKind::Slice || sty->kind == TypeKind::MutSlice) &&
                          sty->elem && sty->elem->kind == TypeKind::U8)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                            "subslice requires 'slice<u8>' or 'mut_slice<u8>' operand",
                            "slice<u8> | mut_slice<u8>", type_to_string(*sty)));
                        ok = false;
                    }
                    if (start_ty.has_value() && start_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".start",
                            "subslice start must have type 'i64'",
                            "i64", type_to_string(*start_ty)));
                        ok = false;
                    }
                    if (len_ty.has_value() && len_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".len",
                            "subslice len must have type 'i64'",
                            "i64", type_to_string(*len_ty)));
                        ok = false;
                    }
                    if (!ok || !sty.has_value() || !start_ty.has_value() || !len_ty.has_value()) {
                        return std::nullopt;
                    }
                    return *sty;
                } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        const bool is_qual = (node.var_name.find("::") != std::string::npos);
                        const bool bad_qual = is_qual && !split_qualified_name(node.var_name).has_value();
                        diags_.push_back(make_diag(
                            bad_qual ? ErrorCode::DomainValidationFailed : ErrorCode::UnboundVariable,
                            bad_qual ? "InvalidQualifiedName"
                                     : (is_qual ? "UnknownImportedSymbol" : "UnknownVariable"),
                            path + ".var_name",
                            "Borrow of undeclared variable '" + node.var_name + "'",
                            "declared variable", node.var_name,
                            bad_qual ? std::vector<std::string>{}
                                     : rank_visible_var_candidates(node.var_name)));
                        return std::nullopt;
                    }
                    if (imported_private_globals_.contains(node.var_name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "VisibilityViolation",
                            path + ".var_name",
                            "Cannot borrow private imported global '" + node.var_name + "'",
                            "public global", node.var_name));
                        return std::nullopt;
                    }
                    if (is_borrow_kind(var_ty->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NestedBorrow", path + ".var_name",
                            "Cannot borrow variable '" + node.var_name + "' of borrow type '" +
                                type_to_string(*var_ty) + "' (nested borrows are forbidden)",
                            "owned or copy variable", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    if (var_ty->kind == TypeKind::ThreadHandle) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidThreadHandleUsage",
                            path + ".var_name",
                            "Cannot borrow thread_handle variable '" + node.var_name + "'",
                            "non-thread_handle variable", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    return TelosType::make_ref(*var_ty);
                } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        const bool is_qual = (node.var_name.find("::") != std::string::npos);
                        const bool bad_qual = is_qual && !split_qualified_name(node.var_name).has_value();
                        diags_.push_back(make_diag(
                            bad_qual ? ErrorCode::DomainValidationFailed : ErrorCode::UnboundVariable,
                            bad_qual ? "InvalidQualifiedName"
                                     : (is_qual ? "UnknownImportedSymbol" : "UnknownVariable"),
                            path + ".var_name",
                            "Mutable borrow of undeclared variable '" + node.var_name + "'",
                            "declared variable", node.var_name,
                            bad_qual ? std::vector<std::string>{}
                                     : rank_visible_var_candidates(node.var_name)));
                        return std::nullopt;
                    }
                    if (imported_private_globals_.contains(node.var_name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "VisibilityViolation",
                            path + ".var_name",
                            "Cannot mutably borrow private imported global '" + node.var_name + "'",
                            "public global", node.var_name));
                        return std::nullopt;
                    }
                    if (is_borrow_kind(var_ty->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NestedBorrow", path + ".var_name",
                            "Cannot mutably borrow variable '" + node.var_name +
                                "' of borrow type '" + type_to_string(*var_ty) +
                                "' (nested borrows are forbidden)",
                            "owned variable", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    if (var_ty->kind == TypeKind::ThreadHandle) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidThreadHandleUsage",
                            path + ".var_name",
                            "Cannot mutably borrow thread_handle variable '" + node.var_name + "'",
                            "non-thread_handle variable", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    if (is_global_binding(node.var_name)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "ImmutableGlobal", path + ".var_name",
                            "Cannot mutably borrow module global '" + node.var_name +
                                "'; use shared borrow, with_lock, or atomic operations",
                            "local variable", node.var_name));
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
                    if ((op_ty->kind != TypeKind::Ref && op_ty->kind != TypeKind::MutRef &&
                         op_ty->kind != TypeKind::Box) || !op_ty->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".operand",
                            "deref requires 'ref<T>', 'mut_ref<T>', or 'box<T>' operand",
                            "ref<T> | mut_ref<T> | box<T>", type_to_string(*op_ty)));
                        return std::nullopt;
                    }
                    return *op_ty->elem;
                } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                    return TelosType{TypeKind::U32};
                } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                    return TelosType{TypeKind::U64};
                } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                    return TelosType{TypeKind::F32};
                } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                    return TelosType{TypeKind::F64};
                } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                    const bool tgt_ok = validate_type(node.target_type, path + ".target_type",
                                                      /*allow_void=*/false, /*forbid_borrow=*/true);
                    std::optional<TelosType> op_ty;
                    if (!node.operand) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".operand",
                            "Cast expression has null operand", "non-null Expr", "null"));
                    } else {
                        op_ty = check_expr(*node.operand, path + ".operand", depth + 1, allowed_effects);
                    }
                    if (tgt_ok && !is_castable_scalar(node.target_type.kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".target_type",
                            "cast target type must be a numeric/bool scalar",
                            "bool | u8 | i32 | i64 | u32 | u64 | f32 | f64",
                            type_to_string(node.target_type)));
                        return std::nullopt;
                    }
                    if (op_ty.has_value() && !is_castable_scalar(op_ty->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".operand",
                            "cast operand must be a numeric/bool scalar",
                            "bool | u8 | i32 | i64 | u32 | u64 | f32 | f64",
                            type_to_string(*op_ty)));
                        return std::nullopt;
                    }
                    return (tgt_ok && op_ty.has_value()) ? std::optional<TelosType>(node.target_type)
                                                         : std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                    std::optional<TelosType> op_ty;
                    if (!node.operand) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".operand",
                            "BitCast expression has null operand", "non-null Expr", "null"));
                    } else {
                        op_ty = check_expr(*node.operand, path + ".operand", depth + 1, allowed_effects);
                    }
                    const bool tgt_is_pair_member =
                        node.target_type.kind == TypeKind::F64 ||
                        node.target_type.kind == TypeKind::U64 ||
                        node.target_type.kind == TypeKind::F32 ||
                        node.target_type.kind == TypeKind::U32 ||
                        node.target_type.kind == TypeKind::Handle;
                    if (!tgt_is_pair_member) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "InvalidBitCast", path + ".target_type",
                            "bitcast target type must be one of f64, u64, f32, u32, or handle<Tag>",
                            "f64 | u64 | f32 | u32 | handle<Tag>", type_to_string(node.target_type)));
                        return std::nullopt;
                    }
                    if (!op_ty.has_value()) {
                        return std::nullopt;
                    }
                    const bool is_handle_pair =
                        (op_ty->kind == TypeKind::Handle && node.target_type.kind == TypeKind::U64) ||
                        (op_ty->kind == TypeKind::U64 && node.target_type.kind == TypeKind::Handle);
                    if (is_handle_pair && (allowed_effects & EffectBits::Ffi) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "bitcast between handle<Tag> and u64 requires effect 'ffi'",
                            "ffi", format_effects(allowed_effects)));
                    }
                    const bool valid_pair =
                        (op_ty->kind == TypeKind::F64 && node.target_type.kind == TypeKind::U64) ||
                        (op_ty->kind == TypeKind::U64 && node.target_type.kind == TypeKind::F64) ||
                        (op_ty->kind == TypeKind::F32 && node.target_type.kind == TypeKind::U32) ||
                        (op_ty->kind == TypeKind::U32 && node.target_type.kind == TypeKind::F32) ||
                        is_handle_pair;
                    if (!valid_pair) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "InvalidBitCast", path,
                            "bitcast permits f64<->u64, f32<->u32, or handle<Tag><->u64; cannot bitcast '" +
                                type_to_string(*op_ty) + "' to '" +
                                type_to_string(node.target_type) + "'",
                            "f64<->u64 | f32<->u32 | handle<Tag><->u64",
                            type_to_string(*op_ty) + " -> " + type_to_string(node.target_type)));
                        return std::nullopt;
                    }
                    return node.target_type;
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    if ((allowed_effects & EffectBits::Alloc) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "box_new requires effect 'alloc'",
                            "alloc", format_effects(allowed_effects)));
                    }
                    bool elem_ok = validate_type(
                        node.elem_type, path + ".elem_type", /*allow_void=*/false,
                        /*forbid_borrow=*/true, /*depth=*/2, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (elem_ok && contains_slice_type_canonical(canon_elem)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem_type",
                            "box_new cannot store borrowed slice type '" +
                                type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice",
                            type_to_string(node.elem_type)));
                        elem_ok = false;
                    }
                    if (!node.value) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".value",
                            "box_new has null value", "non-null Expr", "null"));
                    } else {
                        const auto vty = check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                        if (elem_ok && vty.has_value() && *vty != canon_elem) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "box_new value type does not match elem_type",
                                type_to_string(canon_elem), type_to_string(*vty)));
                        }
                    }
                    if (!elem_ok) return std::nullopt;
                    return TelosType::make_result(TelosType::make_box(canon_elem),
                                                  TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    if ((allowed_effects & EffectBits::Alloc) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "buf_alloc requires effect 'alloc'",
                            "alloc", format_effects(allowed_effects)));
                    }
                    bool elem_ok = validate_type(
                        node.elem_type, path + ".elem_type", /*allow_void=*/false,
                        /*forbid_borrow=*/true, /*depth=*/2, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (elem_ok && contains_slice_type_canonical(canon_elem)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem_type",
                            "buf_alloc cannot store borrowed slice type '" +
                                type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice",
                            type_to_string(node.elem_type)));
                        elem_ok = false;
                    }
                    if (node.align_bytes != 0 &&
                        (node.align_bytes > 4096 || (node.align_bytes & (node.align_bytes - 1)) != 0)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidAlignment", path + ".align",
                            "buf_alloc alignment " + std::to_string(node.align_bytes) +
                                " must be a power of two in [1, 4096]",
                            "power of 2 in [1, 4096]", std::to_string(node.align_bytes)));
                        elem_ok = false;
                    }
                    if (!node.len) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".len",
                            "buf_alloc has null len", "non-null Expr", "null"));
                    } else {
                        const auto lty = check_expr(*node.len, path + ".len", depth + 1, allowed_effects);
                        if (lty.has_value() && !is_signed_int(lty->kind)) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".len",
                                "buf_alloc length must have type 'i32' or 'i64'",
                                "i32 | i64", type_to_string(*lty)));
                        }
                    }
                    if (!elem_ok) return std::nullopt;
                    return TelosType::make_result(TelosType::make_buf(canon_elem),
                                                  TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                    TelosType sb_ty = TelosType::make_stack_buf(node.elem_type, node.len);
                    if (!validate_type(sb_ty, path, /*allow_void=*/false, /*forbid_borrow=*/true,
                                       /*depth=*/1, "BorrowInAggregate", true)) {
                        return std::nullopt;
                    }
                    return canonicalize_local_type(sb_ty);
                } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                    if ((allowed_effects & EffectBits::Alloc) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EffectViolation", path,
                            "arena_create requires 'alloc' effect",
                            "effects include alloc", "missing alloc"));
                    }
                    if (node.align_bytes != 0 &&
                        (node.align_bytes > 4096 || (node.align_bytes & (node.align_bytes - 1)) != 0)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidAlignment", path + ".align",
                            "arena_create alignment " + std::to_string(node.align_bytes) +
                                " must be a power of two in [1, 4096]",
                            "power of 2 in [1, 4096]", std::to_string(node.align_bytes)));
                    }
                    if (!node.cap) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".cap",
                            "arena_create has null cap", "non-null Expr", "null"));
                    } else {
                        const auto cty = check_expr(*node.cap, path + ".cap", depth + 1, allowed_effects);
                        if (cty.has_value() && !is_signed_int(cty->kind)) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".cap",
                                "arena_create capacity must have type 'i32' or 'i64'",
                                "i32 | i64", type_to_string(*cty)));
                        }
                    }
                    return TelosType::make_result(TelosType{TypeKind::Arena},
                                                  TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                    // O(1) bump allocation NEVER calls malloc -> zero EffectBits::Alloc!
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "arena_alloc on undeclared variable '" + node.var_name + "'",
                            "declared arena or mut_ref<arena> variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                    } else {
                        const TelosType* u = &(*var_ty);
                        bool requires_write_mem = false;
                        while ((u->kind == TypeKind::Own || u->kind == TypeKind::MutRef) && u->elem) {
                            if (u->kind == TypeKind::MutRef) requires_write_mem = true;
                            u = u->elem.get();
                        }
                        if (u->kind != TypeKind::Arena) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                                "arena_alloc requires 'arena', 'own<arena>', or 'mut_ref<arena>' variable",
                                "arena | mut_ref<arena>", type_to_string(*var_ty)));
                        }
                        const bool guard_authorized =
                            is_lock_guard_var(node.var_name) &&
                            ((allowed_effects & EffectBits::Lock) != 0);
                        if (requires_write_mem && !guard_authorized &&
                            (allowed_effects & EffectBits::WriteMem) == 0) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "EffectViolation", path,
                                "arena_alloc through mut_ref<arena> requires 'write_mem' effect",
                                "effects include write_mem", "missing write_mem"));
                        }
                    }
                    bool elem_ok = validate_type(node.elem_type, path + ".elem_type", false, true,
                                                 /*depth=*/1, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (elem_ok &&
                        (contains_slice_type_canonical(canon_elem) ||
                         !is_copy_type(node.elem_type, mod_, imports_))) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidArenaElem", path + ".elem_type",
                            "arena_alloc element type '" + type_to_string(node.elem_type) +
                                "' must be a scalar or Copy type without slices",
                            "scalar or Copy type", type_to_string(node.elem_type)));
                        elem_ok = false;
                    }
                    if (node.align_bytes != 0 &&
                        (node.align_bytes > 4096 || (node.align_bytes & (node.align_bytes - 1)) != 0)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidAlignment", path + ".align",
                            "arena_alloc alignment " + std::to_string(node.align_bytes) +
                                " must be a power of two in [1, 4096]",
                            "power of 2 in [1, 4096]", std::to_string(node.align_bytes)));
                        elem_ok = false;
                    }
                    if (!node.len) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".len",
                            "arena_alloc has null len", "non-null Expr", "null"));
                    } else {
                        const auto lty = check_expr(*node.len, path + ".len", depth + 1, allowed_effects);
                        if (lty.has_value() && !is_signed_int(lty->kind)) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".len",
                                "arena_alloc length must have type 'i32' or 'i64'",
                                "i32 | i64", type_to_string(*lty)));
                        }
                    }
                    if (!elem_ok) return std::nullopt;
                    return TelosType::make_result(TelosType::make_mut_slice(canon_elem),
                                                  TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                     std::is_same_v<T, Expr::ArenaCap>) {
                    const char* op_name =
                        std::is_same_v<T, Expr::ArenaUsed> ? "arena_used" : "arena_cap";
                    if (!node.arena) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".arena",
                            std::string(op_name) + " has null arena", "non-null Expr", "null"));
                        return std::nullopt;
                    }
                    const auto aty = check_expr(*node.arena, path + ".arena", depth + 1, allowed_effects);
                    if (!aty.has_value()) return std::nullopt;
                    const TelosType* unwrapped = &(*aty);
                    if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::MutRef ||
                         unwrapped->kind == TypeKind::Own) && unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind != TypeKind::Arena) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".arena",
                            std::string(op_name) + " requires 'arena', 'ref<arena>', or 'mut_ref<arena>'",
                            "arena | ref<arena> | mut_ref<arena>", type_to_string(*aty)));
                        return std::nullopt;
                    }
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (!node.buf) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".buf",
                            "buf_len has null buf", "non-null Expr", "null"));
                        return std::nullopt;
                    }
                    const auto bty = check_expr(*node.buf, path + ".buf", depth + 1, allowed_effects);
                    if (!bty.has_value()) return std::nullopt;
                    const TelosType* unwrapped = &(*bty);
                    if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::MutRef ||
                         unwrapped->kind == TypeKind::Own) && unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind != TypeKind::Buf && unwrapped->kind != TypeKind::StackBuf) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".buf",
                            "buf_len requires 'buf<T>', 'stack_buf<T,N>', 'ref<...>', or 'mut_ref<...>'",
                            "buf<T> | stack_buf<T,N>", type_to_string(*bty)));
                        return std::nullopt;
                    }
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::BufAsSlice>) {
                    if (!allow_buf_as_slice) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EscapingBorrow", path,
                            "buf_as_slice creates a second-class borrowed slice and may only appear "
                            "directly as an argument to call, spawn, slice_len, slice_index, "
                            "subslice, or slice_copy",
                            "direct call, spawn, slice_len, slice_index, subslice, or slice_copy operand",
                            "buf_as_slice(" + node.var_name + ")"));
                    }
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "buf_as_slice on undeclared variable '" + node.var_name + "'",
                            "declared buf variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                        return std::nullopt;
                    }
                    const TelosType* unwrapped = &(*var_ty);
                    if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::MutRef ||
                         unwrapped->kind == TypeKind::Own) && unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if ((unwrapped->kind != TypeKind::Buf && unwrapped->kind != TypeKind::StackBuf) ||
                        !unwrapped->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                            "buf_as_slice requires 'buf<T>', 'stack_buf<T,N>', 'ref<...>', or 'mut_ref<...>'",
                            "buf<T> | stack_buf<T,N>", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    return TelosType::make_slice(*unwrapped->elem);
                } else if constexpr (std::is_same_v<T, Expr::BufAsMutSlice>) {
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "buf_as_mut_slice on undeclared variable '" + node.var_name + "'",
                            "declared buf variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                        return std::nullopt;
                    }
                    const TelosType* unwrapped = &(*var_ty);
                    if ((unwrapped->kind == TypeKind::MutRef || unwrapped->kind == TypeKind::Own) &&
                        unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if ((unwrapped->kind != TypeKind::Buf && unwrapped->kind != TypeKind::StackBuf) ||
                        !unwrapped->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".var_name",
                            "buf_as_mut_slice requires owned 'buf<T>', 'stack_buf<T,N>', or 'mut_ref<...>'",
                            "buf<T> | stack_buf<T,N> | mut_ref<...>", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    return TelosType::make_mut_slice(*unwrapped->elem);
                } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                    bool elem_ok = validate_type(
                        node.elem_type, path + ".elem_type", /*allow_void=*/false,
                        /*forbid_borrow=*/true, /*depth=*/1, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (elem_ok && contains_slice_type_canonical(canon_elem)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem_type",
                            "mutex_new cannot store borrowed slice type '" +
                                type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice",
                            type_to_string(node.elem_type)));
                        elem_ok = false;
                    }
                    if (!node.init) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".init",
                            "mutex_new has null init", "non-null Expr", "null"));
                    } else {
                        const auto ity = check_expr(*node.init, path + ".init", depth + 1, allowed_effects);
                        if (elem_ok && ity.has_value() && *ity != canon_elem) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".init",
                                "mutex_new init type does not match elem_type",
                                type_to_string(canon_elem), type_to_string(*ity)));
                        }
                    }
                    if (!elem_ok) return std::nullopt;
                    return TelosType::make_mutex(canon_elem);
                } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                    bool elem_ok = true;
                    if (!is_atomic_elem(node.elem_type.kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidAtomicType", path + ".elem_type",
                            "atomic_new element type must be bool, i32, i64, u32, or u64",
                            "bool | i32 | i64 | u32 | u64", type_to_string(node.elem_type)));
                        elem_ok = false;
                    }
                    if (!node.init) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".init",
                            "atomic_new has null init", "non-null Expr", "null"));
                    } else {
                        const auto ity = check_expr(*node.init, path + ".init", depth + 1, allowed_effects);
                        if (elem_ok && ity.has_value() && *ity != node.elem_type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".init",
                                "atomic_new init type does not match elem_type",
                                type_to_string(node.elem_type), type_to_string(*ity)));
                        }
                    }
                    if (!elem_ok) return std::nullopt;
                    return TelosType::make_atomic(node.elem_type);
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "atomic_load requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    if (node.order == MemoryOrder::Release || node.order == MemoryOrder::AcqRel) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidMemoryOrder", path + ".order",
                            "atomic_load cannot use release or acq_rel memory ordering",
                            "relaxed | acquire | seq_cst",
                            std::string(memory_order_to_string(node.order))));
                    }
                    if (!node.target) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".target",
                            "atomic_load has null target", "non-null Expr", "null"));
                        return std::nullopt;
                    }
                    const auto tgt_ty = check_expr(*node.target, path + ".target", depth + 1, allowed_effects);
                    if (!tgt_ty.has_value()) return std::nullopt;
                    const TelosType* unwrapped = &(*tgt_ty);
                    if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own) &&
                        unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind != TypeKind::Atomic || !unwrapped->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".target",
                            "atomic_load target must be 'atomic<T>' or 'ref<atomic<T>>'",
                            "atomic<T> | ref<atomic<T>>", type_to_string(*tgt_ty)));
                        return std::nullopt;
                    }
                    return *unwrapped->elem;
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "atomic_fetch_add requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    std::optional<TelosType> tgt_ty;
                    std::optional<TelosType> delta_ty;
                    if (!node.target) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".target",
                            "atomic_fetch_add has null target", "non-null Expr", "null"));
                    } else {
                        tgt_ty = check_expr(*node.target, path + ".target", depth + 1, allowed_effects);
                    }
                    if (!node.delta) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".delta",
                            "atomic_fetch_add has null delta", "non-null Expr", "null"));
                    } else {
                        delta_ty = check_expr(*node.delta, path + ".delta", depth + 1, allowed_effects);
                    }
                    if (!tgt_ty.has_value()) return std::nullopt;
                    const TelosType* unwrapped = &(*tgt_ty);
                    if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own) &&
                        unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind != TypeKind::Atomic || !unwrapped->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".target",
                            "atomic_fetch_add target must be 'atomic<int>' or 'ref<atomic<int>>'",
                            "atomic<i32|i64|u32|u64>", type_to_string(*tgt_ty)));
                        return std::nullopt;
                    }
                    if (!is_int_arith(unwrapped->elem->kind)) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".target",
                            "atomic_fetch_add requires integer atomic (i32, i64, u32, u64), not '" +
                                type_to_string(*unwrapped->elem) + "'",
                            "i32 | i64 | u32 | u64", type_to_string(*unwrapped->elem)));
                        return std::nullopt;
                    }
                    if (delta_ty.has_value() && *delta_ty != *unwrapped->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".delta",
                            "atomic_fetch_add delta type does not match atomic element type",
                            type_to_string(*unwrapped->elem), type_to_string(*delta_ty)));
                    }
                    return *unwrapped->elem;
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "atomic_cas requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    if (!is_valid_cas_order(node.success_order, node.failure_order)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "InvalidMemoryOrder",
                            path + ".failure_order",
                            "Invalid atomic_cas memory ordering pair (success=" +
                                std::string(memory_order_to_string(node.success_order)) +
                                ", failure=" + std::string(memory_order_to_string(node.failure_order)) + ")",
                            "failure_order in {relaxed, acquire, seq_cst} and <= success_order",
                            std::string(memory_order_to_string(node.failure_order))));
                    }
                    std::optional<TelosType> tgt_ty;
                    std::optional<TelosType> exp_ty;
                    std::optional<TelosType> des_ty;
                    if (!node.target) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".target",
                            "atomic_cas has null target", "non-null Expr", "null"));
                    } else {
                        tgt_ty = check_expr(*node.target, path + ".target", depth + 1, allowed_effects);
                    }
                    if (!node.expected) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".expected",
                            "atomic_cas has null expected", "non-null Expr", "null"));
                    } else {
                        exp_ty = check_expr(*node.expected, path + ".expected", depth + 1, allowed_effects);
                    }
                    if (!node.desired) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "NullOperand", path + ".desired",
                            "atomic_cas has null desired", "non-null Expr", "null"));
                    } else {
                        des_ty = check_expr(*node.desired, path + ".desired", depth + 1, allowed_effects);
                    }
                    if (tgt_ty.has_value()) {
                        const TelosType* unwrapped = &(*tgt_ty);
                        if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own) &&
                            unwrapped->elem) {
                            unwrapped = unwrapped->elem.get();
                        }
                        if (unwrapped->kind != TypeKind::Atomic || !unwrapped->elem) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".target",
                                "atomic_cas target must be 'atomic<T>' or 'ref<atomic<T>>'",
                                "atomic<T> | ref<atomic<T>>", type_to_string(*tgt_ty)));
                        } else {
                            if (exp_ty.has_value() && *exp_ty != *unwrapped->elem) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch, "TypeMismatch", path + ".expected",
                                    "atomic_cas expected type does not match atomic element type",
                                    type_to_string(*unwrapped->elem), type_to_string(*exp_ty)));
                            }
                            if (des_ty.has_value() && *des_ty != *unwrapped->elem) {
                                diags_.push_back(make_diag(
                                    ErrorCode::TypeMismatch, "TypeMismatch", path + ".desired",
                                    "atomic_cas desired type does not match atomic element type",
                                    type_to_string(*unwrapped->elem), type_to_string(*des_ty)));
                            }
                        }
                    }
                    return TelosType{TypeKind::Bool};
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    if ((allowed_effects & EffectBits::Thread) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "spawn requires effect 'thread'",
                            "thread", format_effects(allowed_effects)));
                    }
                    std::vector<std::optional<TelosType>> arg_types;
                    arg_types.reserve(node.args.size());
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        const std::string apath = path + ".args[" + std::to_string(i) + "]";
                        auto aty = check_expr(node.args[i], apath, depth + 1, allowed_effects,
                                              /*allow_buf_as_slice=*/true);
                        if (aty.has_value() &&
                            (aty->kind == TypeKind::MutRef || aty->kind == TypeKind::MutSlice)) {
                            diags_.push_back(make_diag(
                                ErrorCode::DomainValidationFailed, "DataRaceHazard", apath,
                                "Cannot pass unsynchronized mutable borrow '" + type_to_string(*aty) +
                                    "' across spawn boundary; share ref<mutex<T>> or ref<atomic<T>> instead",
                                "Send/Sync argument (value, ref<T>, or slice<T>)",
                                type_to_string(*aty)));
                        }
                        arg_types.push_back(std::move(aty));
                    }

                    const auto sym_it = symbols_.find(node.callee_id);
                    if (sym_it == symbols_.end()) {
                        const bool is_qual = (node.callee_id.find("::") != std::string::npos);
                        const bool bad_qual = is_qual && !split_qualified_name(node.callee_id).has_value();
                        diags_.push_back(make_diag(
                            bad_qual ? ErrorCode::DomainValidationFailed : ErrorCode::UnknownOp,
                            bad_qual ? "InvalidQualifiedName"
                                     : (is_qual ? "UnknownImportedSymbol" : "UnknownCallee"),
                            path + ".callee_id",
                            "spawn references undeclared symbol '" + node.callee_id + "'",
                            "declared internal function symbol id", node.callee_id,
                            bad_qual ? std::vector<std::string>{}
                                     : dendron::synth::rank_candidates(node.callee_id, fn_id_vocab_, 5)));
                        return std::nullopt;
                    }
                    const SymbolInfo& callee = sym_it->second;
                    if (callee.is_imported && callee.visibility != Visibility::Public) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "VisibilityViolation",
                            path + ".callee_id",
                            "Cannot spawn private imported function '" + node.callee_id + "'",
                            "public function", node.callee_id));
                        return std::nullopt;
                    }
                    if (callee.is_extern) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "SpawnExternForbidden",
                            path + ".callee_id",
                            "spawn target '" + node.callee_id + "' must be an internal function, not extern",
                            "internal FuncDecl", node.callee_id));
                        return std::nullopt;
                    }
                    if (node.args.size() != callee.params.size()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch, "ArgCountMismatch", path + ".args",
                            "spawn of '" + node.callee_id + "' expects " +
                                std::to_string(callee.params.size()) + " argument(s), got " +
                                std::to_string(node.args.size()),
                            std::to_string(callee.params.size()),
                            std::to_string(node.args.size())));
                    }
                    const size_t check_count = std::min(node.args.size(), callee.params.size());
                    for (size_t i = 0; i < check_count; ++i) {
                        if (arg_types[i].has_value() &&
                            (callee.is_imported || is_valid_canonical_value_type(callee.params[i].type)) &&
                            *arg_types[i] != callee.params[i].type) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch",
                                path + ".args[" + std::to_string(i) + "]",
                                "Argument " + std::to_string(i) + " ('" + callee.params[i].name +
                                    "') of spawn '" + node.callee_id + "' has wrong type",
                                type_to_string(callee.params[i].type),
                                type_to_string(*arg_types[i])));
                        }
                    }
                    const uint32_t missing_effects = callee.effects & ~allowed_effects;
                    if (missing_effects != 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EffectViolation", path,
                            "spawn of '" + node.callee_id + "' requires effect(s) [" +
                                format_effects(missing_effects) +
                                "] not permitted by caller effects [" +
                                format_effects(allowed_effects) + "]",
                            "subset of [" + format_effects(allowed_effects) + "]",
                            format_effects(missing_effects)));
                    }
                    if (!is_canonical_type_well_formed(callee.ret_type, /*allow_void=*/true)) {
                        return std::nullopt;
                    }
                    return TelosType::make_thread_handle(callee.ret_type);
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    if ((allowed_effects & EffectBits::Thread) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "join requires effect 'thread'",
                            "thread", format_effects(allowed_effects)));
                    }
                    const auto var_ty = lookup_var(node.handle_var);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".handle_var",
                            "join of undeclared handle variable '" + node.handle_var + "'",
                            "declared thread_handle<R> variable", node.handle_var,
                            rank_visible_var_candidates(node.handle_var)));
                        return std::nullopt;
                    }
                    if (var_ty->kind != TypeKind::ThreadHandle || !var_ty->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".handle_var",
                            "join requires a 'thread_handle<R>' variable",
                            "thread_handle<R>", type_to_string(*var_ty)));
                        return std::nullopt;
                    }
                    return *var_ty->elem;
                } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                    const auto sym_it = symbols_.find(node.callee_id);
                    if (sym_it == symbols_.end()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnknownOp, "UnknownCallee", path + ".callee_id",
                            "fn_addr references undeclared function '" + node.callee_id + "'",
                            "declared function id", node.callee_id));
                        return std::nullopt;
                    }
                    const SymbolInfo& callee = sym_it->second;
                    if (callee.is_imported && callee.visibility != Visibility::Public) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "VisibilityViolation", path + ".callee_id",
                            "Cannot take fn_addr of private imported function '" + node.callee_id + "'",
                            "public function", node.callee_id));
                        return std::nullopt;
                    }
                    std::vector<TelosType> ptypes;
                    ptypes.reserve(callee.params.size());
                    for (const auto& p : callee.params) {
                        ptypes.push_back(p.type);
                    }
                    return TelosType::make_fn_ptr(std::move(ptypes), callee.ret_type, callee.effects);
                } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                    if (node.fn_ptr_type.kind != TypeKind::FnPtr) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".fn_ptr_type",
                            "fn_ptr_null requires a fn_ptr type", "fn_ptr", type_to_string(node.fn_ptr_type)));
                        return std::nullopt;
                    }
                    if (!validate_type(node.fn_ptr_type, path + ".fn_ptr_type", false, false, 0, "InvalidType", true)) {
                        return std::nullopt;
                    }
                    return canonicalize_local_type(node.fn_ptr_type);
                } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                    if (node.operand) {
                        const auto op_ty = check_expr(*node.operand, path + ".operand", depth + 1, allowed_effects);
                        if (op_ty.has_value() && op_ty->kind != TypeKind::FnPtr) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch", path + ".operand",
                                "fn_ptr_is_null requires a fn_ptr operand", "fn_ptr", type_to_string(*op_ty)));
                        }
                    }
                    return TelosType{TypeKind::Bool};
                } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                    std::optional<TelosType> fp_ty;
                    if (node.callee) {
                        fp_ty = check_expr(*node.callee, path + ".callee", depth + 1, allowed_effects);
                    }
                    std::vector<std::optional<TelosType>> arg_types;
                    arg_types.reserve(node.args.size());
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        arg_types.push_back(check_expr(
                            node.args[i], path + ".args[" + std::to_string(i) + "]",
                            depth + 1, allowed_effects, /*allow_buf_as_slice=*/true));
                    }
                    if (!fp_ty.has_value()) return std::nullopt;
                    if (fp_ty->kind != TypeKind::FnPtr || !fp_ty->elem) {
                        diags_.push_back(make_diag(
                            ErrorCode::TypeMismatch, "TypeMismatch", path + ".callee",
                            "call_indirect callee must have fn_ptr type", "fn_ptr", type_to_string(*fp_ty)));
                        return std::nullopt;
                    }
                    const uint32_t missing_eff = fp_ty->fn_effects & ~allowed_effects;
                    if (missing_eff != 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EffectViolation", path,
                            "call_indirect requires effect(s) [" + format_effects(missing_eff) +
                                "] not permitted by caller effects [" + format_effects(allowed_effects) + "]",
                            "subset of [" + format_effects(allowed_effects) + "]", format_effects(missing_eff)));
                    }
                    if (node.args.size() != fp_ty->fn_params.size()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch, "ArgCountMismatch", path + ".args",
                            "call_indirect expects " + std::to_string(fp_ty->fn_params.size()) +
                                " argument(s), got " + std::to_string(node.args.size()),
                            std::to_string(fp_ty->fn_params.size()), std::to_string(node.args.size())));
                    }
                    const size_t ncheck = std::min(node.args.size(), fp_ty->fn_params.size());
                    for (size_t i = 0; i < ncheck; ++i) {
                        if (arg_types[i].has_value() && !types_assignable(*arg_types[i], fp_ty->fn_params[i])) {
                            diags_.push_back(make_diag(
                                ErrorCode::TypeMismatch, "TypeMismatch",
                                path + ".args[" + std::to_string(i) + "]",
                                "call_indirect argument " + std::to_string(i) + " type mismatch",
                                type_to_string(fp_ty->fn_params[i]), type_to_string(*arg_types[i])));
                        }
                    }
                    return *fp_ty->elem;
                } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                    return TelosType::make_condvar();
                } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "condvar_wait_timeout requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    if (node.condvar) {
                        const auto cv_ty = check_expr(*node.condvar, path + ".condvar", depth + 1, allowed_effects);
                        if (cv_ty.has_value()) {
                            const TelosType* u = &(*cv_ty);
                            while ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own || u->kind == TypeKind::Arc) && u->elem) u = u->elem.get();
                            if (u->kind != TypeKind::CondVar) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".condvar",
                                    "condvar_wait_timeout condvar target must have type 'condvar'", "condvar", type_to_string(*cv_ty)));
                            }
                        }
                    }
                    if (node.mutex) {
                        const auto mtx_ty = check_expr(*node.mutex, path + ".mutex", depth + 1, allowed_effects);
                        if (mtx_ty.has_value()) {
                            const TelosType* u = &(*mtx_ty);
                            while ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own || u->kind == TypeKind::Arc) && u->elem) u = u->elem.get();
                            if (u->kind != TypeKind::Mutex) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".mutex",
                                    "condvar_wait_timeout mutex target must have type 'mutex<T>'", "mutex<T>", type_to_string(*mtx_ty)));
                            }
                        }
                    }
                    if (node.timeout_ns) {
                        const auto t_ty = check_expr(*node.timeout_ns, path + ".timeout_ns", depth + 1, allowed_effects);
                        if (t_ty.has_value() && t_ty->kind != TypeKind::I64) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".timeout_ns",
                                "condvar_wait_timeout timeout_ns must have type 'i64'", "i64", type_to_string(*t_ty)));
                        }
                    }
                    return TelosType{TypeKind::Bool};
                } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                    const bool elem_ok = validate_type(node.elem_type, path + ".elem_type", false, true, 0, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (node.init) {
                        const auto init_ty = check_expr(*node.init, path + ".init", depth + 1, allowed_effects);
                        if (elem_ok && init_ty.has_value() && !types_assignable(*init_ty, canon_elem)) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".init",
                                "rwlock_new initializer type mismatch", type_to_string(canon_elem), type_to_string(*init_ty)));
                        }
                    }
                    return TelosType::make_rwlock(canon_elem);
                } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                    if ((allowed_effects & EffectBits::Alloc) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "arc_new requires effect 'alloc'", "alloc", format_effects(allowed_effects)));
                    }
                    const bool elem_ok = validate_type(node.elem_type, path + ".elem_type", false, true, 0, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (elem_ok && contains_slice_type_canonical(canon_elem)) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem_type",
                            "arc_new cannot store borrowed slice type '" +
                                type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice",
                            type_to_string(node.elem_type)));
                        return std::nullopt;
                    }
                    if (node.value) {
                        const auto val_ty = check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                        if (elem_ok && val_ty.has_value() && !types_assignable(*val_ty, canon_elem)) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "arc_new value type mismatch", type_to_string(canon_elem), type_to_string(*val_ty)));
                        }
                    }
                    if (!elem_ok) return std::nullopt;
                    return TelosType::make_result(TelosType::make_arc(canon_elem),
                                                  TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                    if ((allowed_effects & EffectBits::ReadMem) == 0 || (allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "arc_clone requires effects 'read_mem' and 'lock'", "read_mem, lock", format_effects(allowed_effects)));
                    }
                    if (!node.arc) return std::nullopt;
                    const auto a_ty = check_expr(*node.arc, path + ".arc", depth + 1, allowed_effects);
                    if (!a_ty.has_value()) return std::nullopt;
                    const TelosType* u = &(*a_ty);
                    if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    if (u->kind != TypeKind::Arc || !u->elem) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".arc",
                            "arc_clone requires 'arc<T>' or 'ref<arc<T>>'", "arc<T>", type_to_string(*a_ty)));
                        return std::nullopt;
                    }
                    return TelosType::make_arc(*u->elem);
                } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                    if ((allowed_effects & EffectBits::ReadMem) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "arc_deref requires effect 'read_mem'", "read_mem", format_effects(allowed_effects)));
                    }
                    if (!node.arc) return std::nullopt;
                    const auto a_ty = check_expr(*node.arc, path + ".arc", depth + 1, allowed_effects);
                    if (!a_ty.has_value()) return std::nullopt;
                    const TelosType* u = &(*a_ty);
                    if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    if (u->kind != TypeKind::Arc || !u->elem) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".arc",
                            "arc_deref requires 'arc<T>' or 'ref<arc<T>>'", "arc<T>", type_to_string(*a_ty)));
                        return std::nullopt;
                    }
                    return TelosType::make_ref(*u->elem);
                } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                    if ((allowed_effects & EffectBits::ReadMem) == 0 || (allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "arc_strong_count requires effects 'read_mem' and 'lock'", "read_mem, lock", format_effects(allowed_effects)));
                    }
                    if (node.arc) {
                        const auto a_ty = check_expr(*node.arc, path + ".arc", depth + 1, allowed_effects);
                        if (a_ty.has_value()) {
                            const TelosType* u = &(*a_ty);
                            if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                            if (u->kind != TypeKind::Arc) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".arc",
                                    "arc_strong_count requires 'arc<T>'", "arc<T>", type_to_string(*a_ty)));
                            }
                        }
                    }
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs> ||
                                     std::is_same_v<T, Expr::ClockRealtimeNs>) {
                    if ((allowed_effects & EffectBits::Io) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "clock intrinsic requires effect 'io'", "io", format_effects(allowed_effects)));
                    }
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                    const bool elem_ok = validate_type(node.elem_type, path + ".elem_type", false, true, 0, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (elem_ok && contains_slice_type_canonical(canon_elem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem_type",
                            "vec_new cannot store borrowed slice type", "owned or copy type", type_to_string(node.elem_type)));
                        return std::nullopt;
                    }
                    if (!elem_ok) return std::nullopt;
                    return TelosType::make_vec(canon_elem);
                } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap>) {
                    if (!node.vec) return std::nullopt;
                    const auto v_ty = check_expr(*node.vec, path + ".vec", depth + 1, allowed_effects);
                    if (v_ty.has_value()) {
                        const TelosType* u = &(*v_ty);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind != TypeKind::Vec) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                                "vec_len/vec_cap requires 'vec<T>'", "vec<T>", type_to_string(*v_ty)));
                        }
                    }
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                    if ((allowed_effects & (EffectBits::WriteMem | EffectBits::Alloc)) !=
                        (EffectBits::WriteMem | EffectBits::Alloc)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "vec_push requires effects 'write_mem' and 'alloc'", "write_mem, alloc",
                            format_effects(allowed_effects)));
                    }
                    if (!node.vec || !node.value) return std::nullopt;
                    const auto v_ty = check_expr(*node.vec, path + ".vec", depth + 1, allowed_effects);
                    const auto x_ty = check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                    if (!v_ty.has_value()) return std::nullopt;
                    const TelosType* u = &(*v_ty);
                    if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    if (u->kind != TypeKind::Vec || !u->elem) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                            "vec_push target must be 'vec<T>' or 'mut_ref<vec<T>>'", "vec<T>", type_to_string(*v_ty)));
                        return std::nullopt;
                    }
                    if (x_ty.has_value() && !types_assignable(*x_ty, *u->elem)) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                            "vec_push value type mismatch", type_to_string(*u->elem), type_to_string(*x_ty)));
                    }
                    return TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::VecPop>) {
                    if ((allowed_effects & (EffectBits::ReadMem | EffectBits::WriteMem)) !=
                        (EffectBits::ReadMem | EffectBits::WriteMem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "vec_pop requires effects 'read_mem' and 'write_mem'", "read_mem, write_mem",
                            format_effects(allowed_effects)));
                    }
                    if (!node.vec) return std::nullopt;
                    const auto v_ty = check_expr(*node.vec, path + ".vec", depth + 1, allowed_effects);
                    if (!v_ty.has_value()) return std::nullopt;
                    const TelosType* u = &(*v_ty);
                    if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    if (u->kind != TypeKind::Vec || !u->elem) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                            "vec_pop target must be 'vec<T>' or 'mut_ref<vec<T>>'", "vec<T>", type_to_string(*v_ty)));
                        return std::nullopt;
                    }
                    return TelosType::make_result(*u->elem, TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                     std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                    constexpr bool needs_write = std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>;
                    const uint32_t req_eff = needs_write ? (EffectBits::ReadMem | EffectBits::WriteMem) : EffectBits::ReadMem;
                    if ((allowed_effects & req_eff) != req_eff) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "vec index/remove operation missing required memory effect",
                            format_effects(req_eff), format_effects(allowed_effects)));
                    }
                    if (!node.vec || !node.index) return std::nullopt;
                    const auto v_ty = check_expr(*node.vec, path + ".vec", depth + 1, allowed_effects);
                    const auto i_ty = check_expr(*node.index, path + ".index", depth + 1, allowed_effects);
                    if (i_ty.has_value() && i_ty->kind != TypeKind::I64) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".index",
                            "vec index must be 'i64'", "i64", type_to_string(*i_ty)));
                    }
                    if (!v_ty.has_value()) return std::nullopt;
                    const TelosType* u = &(*v_ty);
                    if constexpr (needs_write) {
                        if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    } else {
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                    }
                    if (u->kind != TypeKind::Vec || !u->elem) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                            "vec operation target must be 'vec<T>'", "vec<T>", type_to_string(*v_ty)));
                        return std::nullopt;
                    }
                    if constexpr (std::is_same_v<T, Expr::VecGet>) {
                        return *u->elem;
                    } else if constexpr (std::is_same_v<T, Expr::VecBorrow>) {
                        return TelosType::make_ref(*u->elem);
                    } else if constexpr (std::is_same_v<T, Expr::VecBorrowMut>) {
                        return TelosType::make_mut_ref(*u->elem);
                    } else {
                        return TelosType::make_result(*u->elem, TelosType{TypeKind::I32});
                    }
                } else if constexpr (std::is_same_v<T, Expr::VecAsSlice> || std::is_same_v<T, Expr::VecAsMutSlice>) {
                    constexpr bool is_mut = std::is_same_v<T, Expr::VecAsMutSlice>;
                    if (!node.vec) return std::nullopt;
                    const auto v_ty = check_expr(*node.vec, path + ".vec", depth + 1, allowed_effects);
                    if (!v_ty.has_value()) return std::nullopt;
                    const TelosType* u = &(*v_ty);
                    if (is_mut) {
                        if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                    } else {
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                    }
                    if (u->kind != TypeKind::Vec || !u->elem) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                            "vec_as_slice requires 'vec<T>'", "vec<T>", type_to_string(*v_ty)));
                        return std::nullopt;
                    }
                    return is_mut ? TelosType::make_mut_slice(*u->elem) : TelosType::make_slice(*u->elem);
                } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                    if ((allowed_effects & EffectBits::Alloc) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "arc_new_with_drop requires effect 'alloc'", "alloc", format_effects(allowed_effects)));
                    }
                    const bool elem_ok = validate_type(node.elem_type, path + ".elem_type", false, true, 0, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (elem_ok && contains_slice_type_canonical(canon_elem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "EscapingBorrow", path + ".elem_type",
                            "arc_new_with_drop cannot store borrowed slice type", "owned or copy type", type_to_string(node.elem_type)));
                        return std::nullopt;
                    }
                    if (node.value) {
                        const auto val_ty = check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                        if (elem_ok && val_ty.has_value() && !types_assignable(*val_ty, canon_elem)) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value",
                                "arc_new_with_drop value type mismatch", type_to_string(canon_elem), type_to_string(*val_ty)));
                        }
                    }
                    if (node.drop_fn) {
                        const auto df_ty = check_expr(*node.drop_fn, path + ".drop_fn", depth + 1, allowed_effects);
                        if (elem_ok && df_ty.has_value()) {
                            const TelosType expected_param = TelosType::make_mut_ref(canon_elem);
                            const bool sig_ok = df_ty->kind == TypeKind::FnPtr &&
                                                df_ty->fn_params.size() == 1 &&
                                                df_ty->fn_params[0] == expected_param &&
                                                df_ty->elem != nullptr &&
                                                df_ty->elem->kind == TypeKind::Void;
                            if (!sig_ok) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".drop_fn",
                                    "arc_new_with_drop drop_fn must have type fn_ptr<(mut_ref<T>)->void>",
                                    "fn_ptr<(mut_ref<" + type_to_string(canon_elem) + ">)->void>",
                                    type_to_string(*df_ty)));
                            }
                        }
                    }
                    if (!elem_ok) return std::nullopt;
                    return TelosType::make_result(TelosType::make_arc(canon_elem), TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                    if ((allowed_effects & EffectBits::Ffi) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "arc_into_raw requires effect 'ffi'", "ffi", format_effects(allowed_effects)));
                    }
                    if (node.arc) {
                        const auto a_ty = check_expr(*node.arc, path + ".arc", depth + 1, allowed_effects);
                        if (a_ty.has_value()) {
                            const TelosType* u = &(*a_ty);
                            if (u->kind == TypeKind::Own && u->elem) u = u->elem.get();
                            if (u->kind != TypeKind::Arc || !u->elem) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".arc",
                                    "arc_into_raw requires owned 'arc<T>'", "arc<T>", type_to_string(*a_ty)));
                            }
                        }
                    }
                    return TelosType::make_handle(node.tag);
                } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                     std::is_same_v<T, Expr::ArcCloneRaw>) {
                    constexpr bool is_borrow = std::is_same_v<T, Expr::ArcBorrowRaw>;
                    constexpr bool is_clone = std::is_same_v<T, Expr::ArcCloneRaw>;
                    const uint32_t req_eff = is_clone ? (EffectBits::Ffi | EffectBits::ReadMem | EffectBits::Lock)
                                           : is_borrow ? (EffectBits::Ffi | EffectBits::ReadMem)
                                                       : EffectBits::Ffi;
                    if ((allowed_effects & req_eff) != req_eff) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "arc_*_raw missing required effect", format_effects(req_eff), format_effects(allowed_effects)));
                    }
                    const bool elem_ok = validate_type(node.elem_type, path + ".elem_type", false, true, 0, "BorrowInAggregate", true);
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (node.raw) {
                        const auto r_ty = check_expr(*node.raw, path + ".raw", depth + 1, allowed_effects);
                        if (r_ty.has_value() && r_ty->kind != TypeKind::Handle) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".raw",
                                "arc_*_raw requires 'handle<Tag>'", "handle<Tag>", type_to_string(*r_ty)));
                        }
                    }
                    if (!elem_ok) return std::nullopt;
                    if constexpr (is_borrow) return TelosType::make_ref(canon_elem);
                    else return TelosType::make_arc(canon_elem);
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub> || std::is_same_v<T, Expr::AtomicSwap>) {
                    constexpr bool is_sub = std::is_same_v<T, Expr::AtomicFetchSub>;
                    if ((allowed_effects & EffectBits::Lock) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            std::string(is_sub ? "atomic_fetch_sub" : "atomic_swap") + " requires effect 'lock'",
                            "lock", format_effects(allowed_effects)));
                    }
                    std::optional<TelosType> tgt_ty;
                    std::optional<TelosType> val_ty;
                    if (node.target) tgt_ty = check_expr(*node.target, path + ".target", depth + 1, allowed_effects);
                    if constexpr (is_sub) {
                        if (node.delta) val_ty = check_expr(*node.delta, path + ".delta", depth + 1, allowed_effects);
                    } else {
                        if (node.value) val_ty = check_expr(*node.value, path + ".value", depth + 1, allowed_effects);
                    }
                    if (!tgt_ty.has_value()) return std::nullopt;
                    const TelosType* unwrapped = &(*tgt_ty);
                    if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::Own) && unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind != TypeKind::Atomic || !unwrapped->elem) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".target",
                            "atomic op target must be 'atomic<T>'", "atomic<T>", type_to_string(*tgt_ty)));
                        return std::nullopt;
                    }
                    if constexpr (is_sub) {
                        if (!is_int_arith(unwrapped->elem->kind)) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".target",
                                "atomic_fetch_sub requires integer atomic", "i32|i64|u32|u64",
                                type_to_string(*unwrapped->elem)));
                            return std::nullopt;
                        }
                    }
                    if (val_ty.has_value() && *val_ty != *unwrapped->elem) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path,
                            "atomic operand type mismatch", type_to_string(*unwrapped->elem), type_to_string(*val_ty)));
                    }
                    return *unwrapped->elem;
                } else if constexpr (std::is_same_v<T, Expr::HandleNull>) {
                    return TelosType::make_handle(node.tag);
                } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                    if (node.operand) {
                        const auto op_ty = check_expr(*node.operand, path + ".operand", depth + 1, allowed_effects);
                        if (op_ty.has_value() && op_ty->kind != TypeKind::Handle) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".operand",
                                "handle_is_null requires 'handle<Tag>'", "handle<Tag>", type_to_string(*op_ty)));
                        }
                    }
                    return TelosType{TypeKind::Bool};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                    constexpr bool is_mut = std::is_same_v<T, Expr::RawPtrAsMutSlice>;
                    if ((allowed_effects & EffectBits::Ffi) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "raw_ptr_as_slice requires effect 'ffi'", "ffi", format_effects(allowed_effects)));
                    }
                    if (node.ptr) {
                        const auto p_ty = check_expr(*node.ptr, path + ".ptr", depth + 1, allowed_effects);
                        if (p_ty.has_value() && p_ty->kind != TypeKind::Handle) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".ptr",
                                "raw_ptr_as_slice ptr must be 'handle<Tag>'", "handle<Tag>", type_to_string(*p_ty)));
                        }
                    }
                    if (node.len) {
                        const auto l_ty = check_expr(*node.len, path + ".len", depth + 1, allowed_effects);
                        if (l_ty.has_value() && l_ty->kind != TypeKind::I64) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".len",
                                "raw_ptr_as_slice len must be 'i64'", "i64", type_to_string(*l_ty)));
                        }
                    }
                    return is_mut ? TelosType::make_mut_slice(TelosType{TypeKind::U8})
                                  : TelosType::make_slice(TelosType{TypeKind::U8});
                } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                    if ((allowed_effects & EffectBits::Ffi) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "slice_as_raw_ptr requires effect 'ffi'", "ffi", format_effects(allowed_effects)));
                    }
                    if (node.slice) {
                        const auto s_ty = check_expr(*node.slice, path + ".slice", depth + 1, allowed_effects,
                                                     /*allow_buf_as_slice=*/true);
                        if (s_ty.has_value() && s_ty->kind != TypeKind::Slice && s_ty->kind != TypeKind::MutSlice) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                                "slice_as_raw_ptr requires 'slice<T>' or 'mut_slice<T>'", "slice<T>", type_to_string(*s_ty)));
                        }
                    }
                    return TelosType::make_handle("RawBuf");
                } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                    if ((allowed_effects & (EffectBits::ReadMem | EffectBits::Ffi)) !=
                        (EffectBits::ReadMem | EffectBits::Ffi)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "os_errno_get requires effects 'read_mem' and 'ffi'", "read_mem, ffi",
                            format_effects(allowed_effects)));
                    }
                    return TelosType{TypeKind::I32};
                } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                    if ((allowed_effects & EffectBits::Io) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "cpu_count requires effect 'io'", "io", format_effects(allowed_effects)));
                    }
                    return TelosType{TypeKind::U32};
                } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                    if ((allowed_effects & (EffectBits::Alloc | EffectBits::Ffi)) !=
                        (EffectBits::Alloc | EffectBits::Ffi)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "aligned_alloc_bytes requires effects 'alloc' and 'ffi'", "alloc, ffi",
                            format_effects(allowed_effects)));
                    }
                    if (node.align) {
                        const auto a_ty = check_expr(*node.align, path + ".align", depth + 1, allowed_effects);
                        if (a_ty.has_value() && a_ty->kind != TypeKind::U64) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".align",
                                "aligned_alloc_bytes align must be 'u64'", "u64", type_to_string(*a_ty)));
                        }
                    }
                    if (node.size) {
                        const auto s_ty = check_expr(*node.size, path + ".size", depth + 1, allowed_effects);
                        if (s_ty.has_value() && s_ty->kind != TypeKind::U64) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".size",
                                "aligned_alloc_bytes size must be 'u64'", "u64", type_to_string(*s_ty)));
                        }
                    }
                    return TelosType::make_handle("RawBuf");
                } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                    if (!node.operand) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "NullOperand",
                            path + ".operand", "strz_as_slice has null operand", "non-null Expr", "null"));
                        return std::nullopt;
                    }
                    const auto op_ty = check_expr(*node.operand, path + ".operand", depth + 1, allowed_effects);
                    if (op_ty.has_value() && op_ty->kind != TypeKind::StrZ) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".operand",
                            "strz_as_slice operand must be 'str_z'", "str_z", type_to_string(*op_ty)));
                    }
                    return TelosType::make_slice(TelosType{TypeKind::U8});
                } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                    const char* op_name = std::is_same_v<T, Expr::SliceCmp> ? "slice_cmp" : "slice_eq";
                    auto check_u8_view = [&](const std::unique_ptr<Expr>& ep, const std::string& p) {
                        if (!ep) {
                            diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "NullOperand",
                                p, std::string(op_name) + " has null operand", "non-null Expr", "null"));
                            return;
                        }
                        const auto sty = check_expr(*ep, p, depth + 1, allowed_effects,
                                                    /*allow_buf_as_slice=*/true);
                        if (!sty.has_value()) return;
                        const TelosType* u = &(*sty);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) &&
                            u->elem && (u->elem->kind == TypeKind::Buf || u->elem->kind == TypeKind::StackBuf)) {
                            u = u->elem.get();
                        }
                        if (!((u->kind == TypeKind::Slice || u->kind == TypeKind::MutSlice ||
                               u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf) &&
                              u->elem && u->elem->kind == TypeKind::U8)) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", p,
                                std::string(op_name) + " requires 'slice<u8>', 'mut_slice<u8>', 'buf<u8>', or 'stack_buf<u8,N>'",
                                "slice<u8> | mut_slice<u8> | buf<u8>", type_to_string(*sty)));
                        }
                    };
                    check_u8_view(node.a, path + ".a");
                    check_u8_view(node.b, path + ".b");
                    return TelosType{std::is_same_v<T, Expr::SliceCmp> ? TypeKind::I32 : TypeKind::Bool};
                } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                    if (node.slice) {
                        const auto sty = check_expr(*node.slice, path + ".slice", depth + 1, allowed_effects,
                                                    /*allow_buf_as_slice=*/true);
                        if (sty.has_value()) {
                            const TelosType* u = &(*sty);
                            if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) &&
                                u->elem && (u->elem->kind == TypeKind::Buf || u->elem->kind == TypeKind::StackBuf)) {
                                u = u->elem.get();
                            }
                            if (!((u->kind == TypeKind::Slice || u->kind == TypeKind::MutSlice ||
                                   u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf) &&
                                  u->elem && u->elem->kind == TypeKind::U8)) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                                    "slice_find_byte requires byte slice/buf operand",
                                    "slice<u8> | mut_slice<u8> | buf<u8>", type_to_string(*sty)));
                            }
                        }
                    }
                    if (node.needle) {
                        const auto nty = check_expr(*node.needle, path + ".needle", depth + 1, allowed_effects);
                        if (nty.has_value() && nty->kind != TypeKind::U8) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".needle",
                                "slice_find_byte needle must have type 'u8'", "u8", type_to_string(*nty)));
                        }
                    }
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                    if ((allowed_effects & (EffectBits::Alloc | EffectBits::WriteMem)) !=
                        (EffectBits::Alloc | EffectBits::WriteMem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "vec_reserve requires effects 'alloc' and 'write_mem'", "alloc, write_mem",
                            format_effects(allowed_effects)));
                    }
                    if (node.vec) {
                        const auto v_ty = check_expr(*node.vec, path + ".vec", depth + 1, allowed_effects);
                        if (v_ty.has_value()) {
                            const TelosType* u = &(*v_ty);
                            if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                            if (u->kind != TypeKind::Vec || !u->elem) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                                    "vec_reserve target must be 'vec<T>' or 'mut_ref<vec<T>>'", "vec<T>",
                                    type_to_string(*v_ty)));
                            }
                        }
                    }
                    if (node.additional) {
                        const auto a_ty = check_expr(*node.additional, path + ".additional", depth + 1, allowed_effects);
                        if (a_ty.has_value() && a_ty->kind != TypeKind::I64) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".additional",
                                "vec_reserve additional must have type 'i64'", "i64", type_to_string(*a_ty)));
                        }
                    }
                    return TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                    if ((allowed_effects & (EffectBits::Alloc | EffectBits::WriteMem)) !=
                        (EffectBits::Alloc | EffectBits::WriteMem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "vec_extend_slice requires effects 'alloc' and 'write_mem'", "alloc, write_mem",
                            format_effects(allowed_effects)));
                    }
                    std::optional<TelosType> elem_ty;
                    if (node.vec) {
                        const auto v_ty = check_expr(*node.vec, path + ".vec", depth + 1, allowed_effects);
                        if (v_ty.has_value()) {
                            const TelosType* u = &(*v_ty);
                            if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                            if (u->kind != TypeKind::Vec || !u->elem) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                                    "vec_extend_slice target must be 'vec<T>' or 'mut_ref<vec<T>>'", "vec<T>",
                                    type_to_string(*v_ty)));
                            } else {
                                elem_ty = *u->elem;
                                if (!is_copy_type(*elem_ty, mod_, imports_)) {
                                    diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".vec",
                                        "vec_extend_slice requires Copy element type", "Copy type",
                                        type_to_string(*elem_ty)));
                                }
                            }
                        }
                    }
                    if (node.src) {
                        const auto s_ty = check_expr(*node.src, path + ".src", depth + 1, allowed_effects,
                                                     /*allow_buf_as_slice=*/true);
                        if (s_ty.has_value()) {
                            const TelosType* u = &(*s_ty);
                            if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) &&
                                u->elem && (u->elem->kind == TypeKind::Buf || u->elem->kind == TypeKind::StackBuf)) {
                                u = u->elem.get();
                            }
                            if (!((u->kind == TypeKind::Slice || u->kind == TypeKind::MutSlice ||
                                   u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf) && u->elem)) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".src",
                                    "vec_extend_slice src must be slice/mut_slice/buf/stack_buf",
                                    "slice<T>", type_to_string(*s_ty)));
                            } else if (elem_ty.has_value() && *u->elem != *elem_ty) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".src",
                                    "vec_extend_slice src element type does not match vec element type",
                                    type_to_string(*elem_ty), type_to_string(*u->elem)));
                            }
                        }
                    }
                    return TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                    constexpr bool is_u16 = std::is_same_v<T, Expr::SliceLoadU16>;
                    bool ok = true;
                    if constexpr (!is_u16) {
                        if (node.target_type.kind != TypeKind::U32 && node.target_type.kind != TypeKind::U64) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".target_type",
                                "slice_load_be target_type must be 'u32' or 'u64'", "u32 | u64",
                                type_to_string(node.target_type)));
                            ok = false;
                        }
                    }
                    if (!node.slice) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "NullOperand",
                            path + ".slice", "slice_load expression has null slice", "non-null Expr", "null"));
                        ok = false;
                    } else {
                        const auto sty = check_expr(*node.slice, path + ".slice", depth + 1, allowed_effects,
                                                    /*allow_buf_as_slice=*/true);
                        if (sty.has_value()) {
                            const TelosType* u = &(*sty);
                            if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) &&
                                u->elem && (u->elem->kind == TypeKind::Buf || u->elem->kind == TypeKind::StackBuf)) {
                                u = u->elem.get();
                            }
                            if (!((u->kind == TypeKind::Slice || u->kind == TypeKind::MutSlice ||
                                   u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf) &&
                                  u->elem && u->elem->kind == TypeKind::U8)) {
                                diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".slice",
                                    "slice_load requires 'slice<u8>', 'mut_slice<u8>', 'buf<u8>', or 'stack_buf<u8,N>'",
                                    "slice<u8> | mut_slice<u8> | buf<u8>", type_to_string(*sty)));
                                ok = false;
                            }
                        }
                    }
                    if (!node.offset) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "NullOperand",
                            path + ".offset", "slice_load expression has null offset", "non-null Expr", "null"));
                        ok = false;
                    } else {
                        const auto oty = check_expr(*node.offset, path + ".offset", depth + 1, allowed_effects);
                        if (oty.has_value() && !is_signed_int(oty->kind)) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".offset",
                                "slice_load offset must have type 'i32' or 'i64'", "i32 | i64",
                                type_to_string(*oty)));
                            ok = false;
                        }
                    }
                    if (!ok) return std::nullopt;
                    if constexpr (is_u16) return TelosType{TypeKind::U32};
                    else return node.target_type;
                } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                    if ((allowed_effects & (EffectBits::Ffi | EffectBits::WriteMem)) !=
                        (EffectBits::Ffi | EffectBits::WriteMem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "var_addr_mut requires effects 'ffi' and 'write_mem'", "ffi, write_mem",
                            format_effects(allowed_effects)));
                    }
                    const auto var_ty = lookup_var(node.var_name);
                    if (!var_ty.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::UnboundVariable, "UnknownVariable", path + ".var_name",
                            "var_addr_mut references undeclared variable '" + node.var_name + "'",
                            "declared local variable", node.var_name,
                            rank_visible_var_candidates(node.var_name)));
                        return std::nullopt;
                    }
                    return TelosType::make_handle("RawBuf");
                } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                    if ((allowed_effects & EffectBits::Ffi) == 0) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "raw_ptr_offset requires effect 'ffi'", "ffi", format_effects(allowed_effects)));
                    }
                    if (node.ptr) {
                        const auto p_ty = check_expr(*node.ptr, path + ".ptr", depth + 1, allowed_effects);
                        if (p_ty.has_value() && p_ty->kind != TypeKind::Handle) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".ptr",
                                "raw_ptr_offset ptr must be 'handle<Tag>'", "handle<Tag>", type_to_string(*p_ty)));
                        }
                    }
                    if (node.byte_offset) {
                        const auto o_ty = check_expr(*node.byte_offset, path + ".byte_offset", depth + 1, allowed_effects);
                        if (o_ty.has_value() && o_ty->kind != TypeKind::I64) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".byte_offset",
                                "raw_ptr_offset byte_offset must be 'i64'", "i64", type_to_string(*o_ty)));
                        }
                    }
                    return TelosType::make_handle("RawBuf");
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                    if ((allowed_effects & (EffectBits::Ffi | EffectBits::ReadMem)) !=
                        (EffectBits::Ffi | EffectBits::ReadMem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "raw_ptr_load_ptr requires effects 'ffi' and 'read_mem'", "ffi, read_mem",
                            format_effects(allowed_effects)));
                    }
                    if (node.ptr) {
                        const auto p_ty = check_expr(*node.ptr, path + ".ptr", depth + 1, allowed_effects);
                        if (p_ty.has_value() && p_ty->kind != TypeKind::Handle) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".ptr",
                                "raw_ptr_load_ptr ptr must be 'handle<Tag>'", "handle<Tag>", type_to_string(*p_ty)));
                        }
                    }
                    return TelosType::make_handle("RawBuf");
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                    if ((allowed_effects & (EffectBits::Ffi | EffectBits::ReadMem)) !=
                        (EffectBits::Ffi | EffectBits::ReadMem)) {
                        diags_.push_back(make_diag(ErrorCode::DomainValidationFailed, "MissingEffect", path,
                            "raw_ptr_load_scalar requires effects 'ffi' and 'read_mem'", "ffi, read_mem",
                            format_effects(allowed_effects)));
                    }
                    if (node.value_type.kind != TypeKind::U32 && node.value_type.kind != TypeKind::U64) {
                        diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".value_type",
                            "raw_ptr_load_scalar value_type must be 'u32' or 'u64'", "u32 | u64",
                            type_to_string(node.value_type)));
                    }
                    if (node.ptr) {
                        const auto p_ty = check_expr(*node.ptr, path + ".ptr", depth + 1, allowed_effects);
                        if (p_ty.has_value() && p_ty->kind != TypeKind::Handle) {
                            diags_.push_back(make_diag(ErrorCode::TypeMismatch, "TypeMismatch", path + ".ptr",
                                "raw_ptr_load_scalar ptr must be 'handle<Tag>'", "handle<Tag>", type_to_string(*p_ty)));
                        }
                    }
                    return node.value_type;
                } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                    if (!validate_type(node.target_type, path + ".target_type",
                                       /*allow_void=*/false, /*forbid_borrow=*/false)) {
                        return std::nullopt;
                    }
                    return TelosType{TypeKind::U64};
                }
            },
            expr.node);
    }

    const TelosModule& mod_;
    const ImportedSymbolTable* imports_ = nullptr;
    std::vector<RepairDiagnostic> diags_;
    std::unordered_map<std::string, std::string> direct_structs_;
    std::unordered_map<std::string, StructDecl> canonical_structs_;
    std::unordered_map<std::string, Visibility> local_struct_vis_;
    std::unordered_set<std::string> imported_private_structs_;
    std::vector<std::string> struct_name_order_;
    std::vector<std::string_view> struct_name_vocab_;
    std::unordered_map<std::string, std::string> direct_enums_;
    std::unordered_map<std::string, EnumDecl> canonical_enums_;
    std::unordered_map<std::string, Visibility> local_enum_vis_;
    std::unordered_set<std::string> imported_private_enums_;
    std::vector<std::string> enum_name_order_;
    std::vector<std::string_view> enum_name_vocab_;
    std::unordered_map<std::string, TelosType> globals_by_name_;
    std::unordered_map<std::string, Visibility> local_global_vis_;
    std::unordered_set<std::string> imported_private_globals_;
    std::unordered_map<std::string, SymbolInfo> symbols_;
    std::unordered_map<std::string, Visibility> local_func_vis_;
    std::vector<std::string> symbol_id_order_;
    std::vector<std::string_view> symbol_id_vocab_;
    std::unordered_map<std::string, size_t> fn_index_by_id_;
    std::unordered_map<std::string, const ImportedFuncView*> imported_funcs_;
    std::vector<std::string> fn_id_order_;
    std::vector<std::string_view> fn_id_vocab_;
    std::unordered_map<std::string, std::string> c_symbols_;
    std::vector<std::unordered_map<std::string, TelosType>> scopes_;
    std::vector<std::unordered_set<std::string>> lock_guard_scopes_;
};

}  // namespace

TypeCheckResult TelosTypeChecker::check(const TelosModule& mod,
                                        const ImportedSymbolTable* imports) const {
    TypeCheckerImpl impl(mod, imports);
    return impl.run();
}

}  // namespace telos
