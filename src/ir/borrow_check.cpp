#include "telos/borrow_check.hpp"

#include "telos/codec.hpp"

#include <algorithm>
#include <cstdint>
#include <map>
#include <optional>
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

RepairDiagnostic make_diag(std::string code,
                           std::string path,
                           std::string message,
                           std::string expected = {},
                           std::string actual = {}) {
    RepairDiagnostic d;
    d.stage = SynthStage::Validate;
    d.error_code = ErrorCode::DomainValidationFailed;
    d.code = std::move(code);
    d.json_path = std::move(path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    return d;
}

bool is_copy_type_impl(const TelosType& t,
                       const std::unordered_map<std::string, const StructDecl*>& structs,
                       const std::unordered_map<std::string, const EnumDecl*>& enums,
                       std::unordered_set<std::string>& visited,
                       uint32_t depth) {
    if (depth > kMaxTypeDepth) {
        return true;
    }
    switch (t.kind) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::StrZ:
        case TypeKind::Slice:
        case TypeKind::Ref:
            return true;
        case TypeKind::Own:
        case TypeKind::MutRef:
        case TypeKind::Handle:
            return false;
        case TypeKind::Result: {
            const bool ok_copy =
                !t.elem || is_copy_type_impl(*t.elem, structs, enums, visited, depth + 1);
            const bool err_copy =
                !t.err_type || is_copy_type_impl(*t.err_type, structs, enums, visited, depth + 1);
            return ok_copy && err_copy;
        }
        case TypeKind::Struct: {
            const auto it = structs.find(t.name);
            if (it == structs.end()) {
                return true;
            }
            if (!visited.insert("S:" + t.name).second) {
                return true;
            }
            bool all_copy = true;
            for (const auto& f : it->second->fields) {
                if (!is_copy_type_impl(f.type, structs, enums, visited, depth + 1)) {
                    all_copy = false;
                    break;
                }
            }
            visited.erase("S:" + t.name);
            return all_copy;
        }
        case TypeKind::Enum: {
            const auto it = enums.find(t.name);
            if (it == enums.end()) {
                return true;
            }
            if (!visited.insert("E:" + t.name).second) {
                return true;
            }
            bool all_copy = true;
            for (const auto& v : it->second->variants) {
                if (v.payload.has_value() &&
                    !is_copy_type_impl(*v.payload, structs, enums, visited, depth + 1)) {
                    all_copy = false;
                    break;
                }
            }
            visited.erase("E:" + t.name);
            return all_copy;
        }
    }
    return true;
}

enum class MoveState : uint8_t {
    Owned,
    Moved,
    MaybeMoved,
};

MoveState join_move_state(MoveState a, MoveState b) noexcept {
    if (a == b) {
        return a;
    }
    return MoveState::MaybeMoved;
}

struct VarSlot {
    TelosType type{};
    bool is_copy = true;
    MoveState state = MoveState::Owned;
};

using ScopeMap = std::unordered_map<std::string, VarSlot>;
using ScopeStack = std::vector<ScopeMap>;

struct CallArgUseCounts {
    uint32_t mut_borrows = 0;
    uint32_t shared_borrows = 0;
    uint32_t direct_uses = 0;
};

void collect_call_arg_uses(const Expr& expr,
                           std::map<std::string, CallArgUseCounts>& counts,
                           uint32_t depth) {
    if (depth > kMaxIrDepth) {
        return;
    }
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                counts[node.var_name].mut_borrows++;
            } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                counts[node.var_name].shared_borrows++;
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                counts[node.name].direct_uses++;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.operand) collect_call_arg_uses(*node.operand, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) collect_call_arg_uses(*node.lhs, counts, depth + 1);
                if (node.rhs) collect_call_arg_uses(*node.rhs, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                for (const auto& a : node.args) collect_call_arg_uses(a, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) collect_call_arg_uses(fv, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) collect_call_arg_uses(*node.base, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) collect_call_arg_uses(*node.payload, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                if (node.value) collect_call_arg_uses(*node.value, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_call_arg_uses(*node.slice, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_call_arg_uses(*node.slice, counts, depth + 1);
                if (node.index) collect_call_arg_uses(*node.index, counts, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (node.operand) collect_call_arg_uses(*node.operand, counts, depth + 1);
            }
        },
        expr.node);
}

class BorrowCheckerImpl {
public:
    explicit BorrowCheckerImpl(const TelosModule& mod) : mod_(mod) {
        for (const auto& s : mod.structs) {
            if (!s.name.empty()) {
                structs_.emplace(s.name, &s);
            }
        }
        for (const auto& e : mod.enums) {
            if (!e.name.empty()) {
                enums_.emplace(e.name, &e);
            }
        }
        for (const auto& ext : mod.externs) {
            if (!ext.id.empty()) {
                callee_ret_types_.emplace(ext.id, ext.ret_type);
            }
        }
        for (const auto& fn : mod.functions) {
            if (!fn.id.empty()) {
                callee_ret_types_.emplace(fn.id, fn.ret_type);
            }
        }
    }

    BorrowCheckResult run() {
        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            check_function(mod_.functions[i], "$.functions[" + std::to_string(i) + "]");
        }
        BorrowCheckResult res;
        res.ok = diags_.empty();
        res.diagnostics = std::move(diags_);
        return res;
    }

private:
    bool is_copy(const TelosType& t) const {
        std::unordered_set<std::string> visited;
        return is_copy_type_impl(t, structs_, enums_, visited, 0);
    }

    static VarSlot* lookup_var(ScopeStack& scopes, const std::string& name) {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            auto found = it->find(name);
            if (found != it->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }

    void check_function(const FuncDecl& fn, const std::string& fn_path) {
        if (fn.ret_type.kind == TypeKind::Ref || fn.ret_type.kind == TypeKind::MutRef) {
            diags_.push_back(make_diag(
                "EscapingBorrow",
                fn_path + ".ret_type",
                "Function '" + fn.name + "' cannot return borrowed type '" +
                    type_to_string(fn.ret_type) + "'",
                "owned or copy return type",
                type_to_string(fn.ret_type)));
        }

        ScopeStack scopes;
        scopes.emplace_back();
        for (const auto& p : fn.params) {
            if (!p.name.empty() && !scopes.back().contains(p.name)) {
                scopes.back().emplace(p.name, VarSlot{p.type, is_copy(p.type), MoveState::Owned});
            }
        }

        (void)check_block(fn.body, fn_path + ".body", scopes, 1);
    }

    bool check_block(const std::vector<Stmt>& stmts,
                     const std::string& base_path,
                     ScopeStack& scopes,
                     uint32_t depth) {
        if (depth > kMaxIrDepth) {
            return false;
        }
        for (size_t i = 0; i < stmts.size(); ++i) {
            if (check_stmt(stmts[i], base_path + "[" + std::to_string(i) + "]", scopes, depth)) {
                return true;
            }
        }
        return false;
    }

    bool check_stmt(const Stmt& stmt,
                    const std::string& path,
                    ScopeStack& scopes,
                    uint32_t depth) {
        if (depth > kMaxIrDepth) {
            return false;
        }
        return std::visit(
            [&](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init.has_value()) {
                        (void)check_expr(*node.init, path + ".init", scopes, /*allow_move=*/true, depth + 1);
                    }
                    if (!node.name.empty()) {
                        scopes.back().insert_or_assign(
                            node.name, VarSlot{node.type, is_copy(node.type), MoveState::Owned});
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    if (VarSlot* slot = lookup_var(scopes, node.name)) {
                        slot->state = MoveState::Owned;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                    if (VarSlot* slot = lookup_var(scopes, node.var_name)) {
                        if (!slot->is_copy && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path + ".var_name",
                                "Cannot mutate field '" + node.field_name + "' on moved variable '" +
                                    node.var_name + "'",
                                "owned variable",
                                node.var_name));
                        }
                    }
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                    if (VarSlot* slot = lookup_var(scopes, node.var_name)) {
                        if (!slot->is_copy && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path + ".var_name",
                                "Cannot deref-assign through moved variable '" + node.var_name + "'",
                                "owned mut_ref variable",
                                node.var_name));
                        }
                    }
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    (void)check_expr(node.expr, path + ".expr", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) {
                        (void)check_expr(*node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    (void)check_expr(node.cond, path + ".cond", scopes, /*allow_move=*/true, depth + 1);
                    const size_t base_scopes = scopes.size();

                    ScopeStack then_scopes = scopes;
                    then_scopes.emplace_back();
                    const bool then_ret =
                        check_block(node.then_body, path + ".then_body", then_scopes, depth + 1);
                    then_scopes.pop_back();

                    ScopeStack else_scopes = scopes;
                    else_scopes.emplace_back();
                    const bool else_ret =
                        check_block(node.else_body, path + ".else_body", else_scopes, depth + 1);
                    else_scopes.pop_back();

                    if (then_ret && else_ret) {
                        return true;
                    }
                    if (!then_ret && else_ret) {
                        scopes = std::move(then_scopes);
                        return false;
                    }
                    if (then_ret && !else_ret) {
                        scopes = std::move(else_scopes);
                        return false;
                    }
                    for (size_t s = 0; s < base_scopes; ++s) {
                        for (auto& [name, slot] : scopes[s]) {
                            slot.state = join_move_state(
                                then_scopes[s].at(name).state, else_scopes[s].at(name).state);
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    const auto sc_ty =
                        check_expr(node.scrutinee, path + ".scrutinee", scopes, /*allow_move=*/true, depth + 1);
                    const size_t base_scopes = scopes.size();

                    std::vector<ScopeStack> fallthrough_arms;
                    for (size_t i = 0; i < node.arms.size(); ++i) {
                        const auto& arm = node.arms[i];
                        const std::string apath = path + ".arms[" + std::to_string(i) + "]";
                        ScopeStack arm_scopes = scopes;
                        arm_scopes.emplace_back();

                        if (arm.bind_name.has_value() && sc_ty.has_value()) {
                            std::optional<TelosType> payload_ty;
                            if (sc_ty->kind == TypeKind::Result && sc_ty->elem && sc_ty->err_type) {
                                if (arm.variant_name == "Ok") {
                                    payload_ty = *sc_ty->elem;
                                } else if (arm.variant_name == "Err") {
                                    payload_ty = *sc_ty->err_type;
                                }
                            } else if (sc_ty->kind == TypeKind::Enum) {
                                if (auto eit = enums_.find(sc_ty->name); eit != enums_.end()) {
                                    for (const auto& v : eit->second->variants) {
                                        if (v.name == arm.variant_name && v.payload.has_value()) {
                                            payload_ty = *v.payload;
                                            break;
                                        }
                                    }
                                }
                            }
                            if (payload_ty.has_value()) {
                                arm_scopes.back().emplace(
                                    *arm.bind_name,
                                    VarSlot{*payload_ty, is_copy(*payload_ty), MoveState::Owned});
                            }
                        }

                        const bool arm_ret =
                            check_block(arm.body, apath + ".body", arm_scopes, depth + 1);
                        arm_scopes.pop_back();
                        if (!arm_ret) {
                            fallthrough_arms.push_back(std::move(arm_scopes));
                        }
                    }

                    if (!node.arms.empty() && fallthrough_arms.empty()) {
                        return true;
                    }
                    if (!fallthrough_arms.empty()) {
                        for (size_t s = 0; s < base_scopes; ++s) {
                            for (auto& [name, slot] : scopes[s]) {
                                MoveState joined = fallthrough_arms[0][s].at(name).state;
                                for (size_t k = 1; k < fallthrough_arms.size(); ++k) {
                                    joined = join_move_state(joined, fallthrough_arms[k][s].at(name).state);
                                }
                                slot.state = joined;
                            }
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    const size_t base_scopes = scopes.size();
                    const ScopeStack pre_loop_scopes = scopes;

                    (void)check_expr(node.cond, path + ".cond", scopes, /*allow_move=*/true, depth + 1);

                    ScopeStack body_scopes = scopes;
                    body_scopes.emplace_back();
                    const bool body_always_returns =
                        check_block(node.body, path + ".body", body_scopes, depth + 1);
                    body_scopes.pop_back();

                    if (!body_always_returns) {
                        // Any outer affine variable that was Owned before the loop and is no longer
                        // definitely Owned at loop back-edge would be moved on a subsequent iteration.
                        std::vector<std::string> loop_moved;
                        for (size_t s = 0; s < base_scopes; ++s) {
                            for (const auto& [name, pre_slot] : pre_loop_scopes[s]) {
                                if (!pre_slot.is_copy && pre_slot.state == MoveState::Owned) {
                                    const MoveState post_state = body_scopes[s].at(name).state;
                                    if (post_state != MoveState::Owned) {
                                        loop_moved.push_back(name);
                                    }
                                }
                            }
                        }
                        std::sort(loop_moved.begin(), loop_moved.end());
                        for (const auto& name : loop_moved) {
                            diags_.push_back(make_diag(
                                "UseAfterMoveInLoop",
                                path,
                                "Affine variable '" + name +
                                    "' is moved inside loop without definite re-initialization",
                                "borrow variable or re-initialize before loop back-edge",
                                name));
                        }
                        // Join 0-iteration state (`scopes`, post-cond) with 1+-iteration state (`body_scopes`)
                        for (size_t s = 0; s < base_scopes; ++s) {
                            for (auto& [name, slot] : scopes[s]) {
                                slot.state = join_move_state(slot.state, body_scopes[s].at(name).state);
                            }
                        }
                    }
                    return false;
                }
            },
            stmt.node);
    }

    std::optional<TelosType> lookup_field_type(const TelosType& base_ty,
                                               const std::string& field_name) const {
        const TelosType* unwrapped = &base_ty;
        while ((unwrapped->kind == TypeKind::Own ||
                unwrapped->kind == TypeKind::Ref ||
                unwrapped->kind == TypeKind::MutRef) &&
               unwrapped->elem) {
            unwrapped = unwrapped->elem.get();
        }
        if (unwrapped->kind != TypeKind::Struct) {
            return std::nullopt;
        }
        const auto sit = structs_.find(unwrapped->name);
        if (sit == structs_.end()) {
            return std::nullopt;
        }
        for (const auto& f : sit->second->fields) {
            if (f.name == field_name) {
                return f.type;
            }
        }
        return std::nullopt;
    }

    std::optional<TelosType> check_expr(const Expr& expr,
                                        const std::string& path,
                                        ScopeStack& scopes,
                                        bool allow_move,
                                        uint32_t depth) {
        if (depth > kMaxIrDepth) {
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
                    VarSlot* slot = lookup_var(scopes, node.name);
                    if (slot == nullptr) {
                        return std::nullopt;
                    }
                    if (!slot->is_copy) {
                        if (slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path,
                                "Use of moved affine variable '" + node.name + "'",
                                "owned (unmoved) variable",
                                node.name));
                        } else if (allow_move) {
                            slot->state = MoveState::Moved;
                        }
                    }
                    return slot->type;
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) return std::nullopt;
                    const auto op_ty =
                        check_expr(*node.operand, path + ".operand", scopes, allow_move, depth + 1);
                    if (node.op == UnaryOp::Not) return TelosType{TypeKind::Bool};
                    return op_ty;
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    std::optional<TelosType> lhs_ty;
                    if (node.lhs) {
                        lhs_ty = check_expr(*node.lhs, path + ".lhs", scopes, allow_move, depth + 1);
                    }
                    if (node.rhs) {
                        (void)check_expr(*node.rhs, path + ".rhs", scopes, allow_move, depth + 1);
                    }
                    switch (node.op) {
                        case BinaryOp::Eq:
                        case BinaryOp::Neq:
                        case BinaryOp::Lt:
                        case BinaryOp::Lte:
                        case BinaryOp::Gt:
                        case BinaryOp::Gte:
                        case BinaryOp::And:
                        case BinaryOp::Or:
                            return TelosType{TypeKind::Bool};
                        default:
                            return lhs_ty;
                    }
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    // Scoped Aliasing Exclusivity Law across all arguments of this call
                    std::map<std::string, CallArgUseCounts> use_counts;
                    for (const auto& arg : node.args) {
                        collect_call_arg_uses(arg, use_counts, depth + 1);
                    }
                    for (const auto& [vname, c] : use_counts) {
                        if (c.mut_borrows > 1 ||
                            (c.mut_borrows >= 1 && (c.shared_borrows >= 1 || c.direct_uses >= 1))) {
                            diags_.push_back(make_diag(
                                "BorrowConflict",
                                path,
                                "Aliasing conflict on variable '" + vname + "' in call to '" +
                                    node.callee_id + "' (exclusive mut_ref cannot alias any other borrow or use)",
                                "at most one exclusive mut_ref with no concurrent borrows or reads",
                                vname));
                        }
                    }

                    for (size_t i = 0; i < node.args.size(); ++i) {
                        (void)check_expr(
                            node.args[i],
                            path + ".args[" + std::to_string(i) + "]",
                            scopes,
                            /*allow_move=*/true,
                            depth + 1);
                    }
                    const auto it = callee_ret_types_.find(node.callee_id);
                    if (it != callee_ret_types_.end()) {
                        return it->second;
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    for (size_t i = 0; i < node.field_values.size(); ++i) {
                        (void)check_expr(
                            node.field_values[i],
                            path + ".field_values[" + std::to_string(i) + "]",
                            scopes,
                            /*allow_move=*/true,
                            depth + 1);
                    }
                    return TelosType::make_struct(node.type_name);
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) return std::nullopt;
                    // Evaluate base without consuming yet so Copy field projection through
                    // mut_ref / own<Struct> does not spuriously move the receiver.
                    const auto base_ty =
                        check_expr(*node.base, path + ".base", scopes, /*allow_move=*/false, depth + 1);
                    if (!base_ty.has_value()) {
                        return std::nullopt;
                    }
                    const auto field_ty = lookup_field_type(*base_ty, node.field_name);
                    if (field_ty.has_value() && !is_copy(*field_ty)) {
                        if (base_ty->kind == TypeKind::Ref || base_ty->kind == TypeKind::MutRef) {
                            diags_.push_back(make_diag(
                                "MoveOutOfBorrow",
                                path,
                                "Cannot move non-Copy field '" + node.field_name +
                                    "' out of borrowed reference",
                                "Copy field type",
                                type_to_string(*field_ty)));
                        } else if (allow_move) {
                            if (const auto* base_var = std::get_if<Expr::Var>(&node.base->node)) {
                                if (VarSlot* slot = lookup_var(scopes, base_var->name)) {
                                    if (!slot->is_copy) {
                                        slot->state = MoveState::Moved;
                                    }
                                }
                            }
                        }
                    }
                    return field_ty;
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) {
                        (void)check_expr(
                            *node.payload, path + ".payload", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return TelosType::make_enum(node.enum_name);
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    if (node.value) {
                        (void)check_expr(
                            *node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return TelosType::make_result(node.ok_type, node.err_type);
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) {
                        (void)check_expr(
                            *node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1);
                    }
                    return TelosType{TypeKind::I64};
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    std::optional<TelosType> sty;
                    if (node.slice) {
                        sty = check_expr(
                            *node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1);
                    }
                    if (node.index) {
                        (void)check_expr(
                            *node.index, path + ".index", scopes, /*allow_move=*/true, depth + 1);
                    }
                    if (sty.has_value() && sty->kind == TypeKind::Slice && sty->elem) {
                        if (!is_copy(*sty->elem)) {
                            diags_.push_back(make_diag(
                                "MoveOutOfBorrow",
                                path,
                                "Cannot move non-Copy element out of slice",
                                "Copy slice element type",
                                type_to_string(*sty->elem)));
                        }
                        return *sty->elem;
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                    VarSlot* slot = lookup_var(scopes, node.var_name);
                    if (slot == nullptr) {
                        return std::nullopt;
                    }
                    if (!slot->is_copy && slot->state != MoveState::Owned) {
                        diags_.push_back(make_diag(
                            "UseAfterMove",
                            path,
                            "Cannot borrow moved affine variable '" + node.var_name + "'",
                            "owned variable",
                            node.var_name));
                    }
                    return TelosType::make_ref(slot->type);
                } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                    VarSlot* slot = lookup_var(scopes, node.var_name);
                    if (slot == nullptr) {
                        return std::nullopt;
                    }
                    if (!slot->is_copy && slot->state != MoveState::Owned) {
                        diags_.push_back(make_diag(
                            "UseAfterMove",
                            path,
                            "Cannot mutably borrow moved affine variable '" + node.var_name + "'",
                            "owned variable",
                            node.var_name));
                    }
                    return TelosType::make_mut_ref(slot->type);
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) return std::nullopt;
                    const auto op_ty = check_expr(
                        *node.operand, path + ".operand", scopes, /*allow_move=*/false, depth + 1);
                    if (!op_ty.has_value() ||
                        (op_ty->kind != TypeKind::Ref && op_ty->kind != TypeKind::MutRef) ||
                        !op_ty->elem) {
                        return std::nullopt;
                    }
                    if (!is_copy(*op_ty->elem)) {
                        diags_.push_back(make_diag(
                            "MoveOutOfBorrow",
                            path,
                            "Cannot dereference non-Copy type '" + type_to_string(*op_ty->elem) +
                                "' out of borrow",
                            "Copy target type",
                            type_to_string(*op_ty->elem)));
                    }
                    return *op_ty->elem;
                }
            },
            expr.node);
    }

    const TelosModule& mod_;
    std::unordered_map<std::string, const StructDecl*> structs_;
    std::unordered_map<std::string, const EnumDecl*> enums_;
    std::unordered_map<std::string, TelosType> callee_ret_types_;
    std::vector<RepairDiagnostic> diags_;
};

}  // namespace

bool is_copy_type(const TelosType& t, const TelosModule& mod) {
    std::unordered_map<std::string, const StructDecl*> structs;
    for (const auto& s : mod.structs) {
        if (!s.name.empty()) {
            structs.emplace(s.name, &s);
        }
    }
    std::unordered_map<std::string, const EnumDecl*> enums;
    for (const auto& e : mod.enums) {
        if (!e.name.empty()) {
            enums.emplace(e.name, &e);
        }
    }
    std::unordered_set<std::string> visited;
    return is_copy_type_impl(t, structs, enums, visited, 0);
}

BorrowCheckResult TelosBorrowChecker::check(const TelosModule& mod) const {
    BorrowCheckerImpl impl(mod);
    return impl.run();
}

}  // namespace telos
