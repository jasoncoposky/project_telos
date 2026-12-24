#include "telos/borrow_check.hpp"

#include "telos/codec.hpp"

#include <algorithm>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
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
                           std::string actual = {},
                           ErrorCode error_code = ErrorCode::DomainValidationFailed) {
    RepairDiagnostic d;
    d.stage = SynthStage::Validate;
    d.error_code = error_code;
    d.code = std::move(code);
    d.json_path = std::move(path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    return d;
}

struct BorrowTypeTables {
    std::unordered_map<std::string, std::string> direct_structs;
    std::unordered_map<std::string, std::string> direct_enums;
    std::unordered_map<std::string, StructDecl> canonical_structs;
    std::unordered_map<std::string, EnumDecl> canonical_enums;
};

TelosType canonicalize_type_with_maps(
    const TelosType& t,
    const std::unordered_map<std::string, std::string>& direct_structs,
    const std::unordered_map<std::string, std::string>& direct_enums,
    uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return t;
    }
    TelosType out = t;
    if (out.kind == TypeKind::Struct) {
        if (const auto it = direct_structs.find(out.name); it != direct_structs.end()) {
            out.name = it->second;
        }
    } else if (out.kind == TypeKind::Enum) {
        if (const auto it = direct_enums.find(out.name); it != direct_enums.end()) {
            out.name = it->second;
        }
    }
    if (out.elem) {
        out.elem = std::make_unique<TelosType>(
            canonicalize_type_with_maps(*out.elem, direct_structs, direct_enums, depth + 1));
    }
    if (out.err_type) {
        out.err_type = std::make_unique<TelosType>(
            canonicalize_type_with_maps(*out.err_type, direct_structs, direct_enums, depth + 1));
    }
    return out;
}

BorrowTypeTables build_borrow_type_tables(const TelosModule& mod,
                                          const ImportedSymbolTable* imports) {
    BorrowTypeTables tables;
    for (const auto& s : mod.structs) {
        if (!s.name.empty()) {
            tables.direct_structs.emplace(s.name, mod.module_name + "::" + s.name);
        }
    }
    for (const auto& e : mod.enums) {
        if (!e.name.empty()) {
            tables.direct_enums.emplace(e.name, mod.module_name + "::" + e.name);
        }
    }
    if (imports != nullptr) {
        for (const auto& [ckey, s] : imports->canonical_structs) {
            tables.canonical_structs.emplace(ckey, s);
        }
        for (const auto& [ckey, e] : imports->canonical_enums) {
            tables.canonical_enums.emplace(ckey, e);
        }
        for (const auto& [alias, view] : imports->modules_by_alias) {
            for (const auto& s : view.structs) {
                if (!s.name.empty()) {
                    const std::string ckey = view.module_name + "::" + s.name;
                    tables.direct_structs.emplace(alias + "::" + s.name, ckey);
                    tables.canonical_structs.emplace(ckey, s);
                }
            }
            for (const auto& e : view.enums) {
                if (!e.name.empty()) {
                    const std::string ckey = view.module_name + "::" + e.name;
                    tables.direct_enums.emplace(alias + "::" + e.name, ckey);
                    tables.canonical_enums.emplace(ckey, e);
                }
            }
        }
    }
    for (const auto& s : mod.structs) {
        if (!s.name.empty()) {
            StructDecl canon = s;
            for (auto& f : canon.fields) {
                f.type = canonicalize_type_with_maps(
                    f.type, tables.direct_structs, tables.direct_enums);
            }
            tables.canonical_structs.insert_or_assign(
                mod.module_name + "::" + s.name, std::move(canon));
        }
    }
    for (const auto& e : mod.enums) {
        if (!e.name.empty()) {
            EnumDecl canon = e;
            for (auto& v : canon.variants) {
                if (v.payload.has_value()) {
                    v.payload = canonicalize_type_with_maps(
                        *v.payload, tables.direct_structs, tables.direct_enums);
                }
            }
            tables.canonical_enums.insert_or_assign(
                mod.module_name + "::" + e.name, std::move(canon));
        }
    }
    return tables;
}

bool is_copy_type_impl(const TelosType& root,
                       const std::unordered_map<std::string, StructDecl>& structs,
                       const std::unordered_map<std::string, EnumDecl>& enums) {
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
            // Fail closed: treat over-deep single-type trees conservatively as affine (non-Copy).
            return false;
        }
        const TelosType& t = *cur.ty;
        switch (t.kind) {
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
            case TypeKind::Slice:
            case TypeKind::Ref:
            case TypeKind::FnPtr:
                break;
            case TypeKind::Own:
            case TypeKind::MutRef:
            case TypeKind::Handle:
            case TypeKind::MutSlice:
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::StackBuf:
            case TypeKind::Arena:
            case TypeKind::Mutex:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle:
            case TypeKind::CondVar:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Vec:
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                return false;
            case TypeKind::Result:
                if (t.elem) {
                    stack.push_back(WorkItem{t.elem.get(), cur.type_depth + 1});
                }
                if (t.err_type) {
                    stack.push_back(WorkItem{t.err_type.get(), cur.type_depth + 1});
                }
                break;
            case TypeKind::Struct: {
                const auto it = structs.find(t.name);
                if (it == structs.end()) {
                    // Fail closed: unknown/unresolved struct is conservatively non-Copy.
                    return false;
                }
                if (it->second.is_linear) {
                    return false;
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
                const auto it = enums.find(t.name);
                if (it == enums.end()) {
                    // Fail closed: unknown/unresolved enum is conservatively non-Copy.
                    return false;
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
        }
    }
    return true;
}

bool is_linear_resource_type_impl(const TelosType& root,
                                  const std::unordered_map<std::string, StructDecl>& structs,
                                  const std::unordered_map<std::string, EnumDecl>& enums) {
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
        if (cur.ty == nullptr || cur.type_depth > kMaxTypeDepth) {
            continue;
        }
        const TelosType& t = *cur.ty;
        switch (t.kind) {
            case TypeKind::Handle:
                if (t.is_linear) {
                    return true;
                }
                break;
            case TypeKind::Own:
            case TypeKind::Box:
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
                const auto it = structs.find(t.name);
                if (it == structs.end()) {
                    break;
                }
                if (it->second.is_linear) {
                    return true;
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
                const auto it = enums.find(t.name);
                if (it == enums.end()) {
                    break;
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
            default:
                break;
        }
    }
    return false;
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

using VarKey = std::pair<size_t, std::string>;

bool is_sync_interior_mut_type(const TelosType& t) noexcept {
    const TelosType* cur = &t;
    while (cur->kind == TypeKind::Own && cur->elem) {
        cur = cur->elem.get();
    }
    return cur->kind == TypeKind::Mutex || cur->kind == TypeKind::Atomic ||
           cur->kind == TypeKind::CondVar || cur->kind == TypeKind::RwLock ||
           cur->kind == TypeKind::Arc;
}

bool is_borrow_kind(TypeKind k) noexcept {
    return k == TypeKind::Ref || k == TypeKind::MutRef || k == TypeKind::MutSlice;
}

struct VarSlot {
    TelosType type{};
    bool is_copy = true;
    MoveState state = MoveState::Owned;
    bool is_global = false;
    bool is_thread_handle = false;
    bool is_linear_resource = false;
    std::set<VarKey> pinned_vars{};
    std::optional<std::string> arena_origin{};
};

using ScopeMap = std::unordered_map<std::string, VarSlot>;
using ScopeStack = std::vector<ScopeMap>;

struct CallArgUseCounts {
    uint32_t mut_borrows = 0;
    uint32_t shared_borrows = 0;
    uint32_t direct_uses = 0;
    uint32_t moving_uses = 0;
};

struct ExprCheckInfo {
    std::optional<TelosType> type;
    bool rooted_in_borrow = false;
    std::optional<std::string> root_var;
    std::set<VarKey> spawn_pins{};
};

class BorrowCheckerImpl {
public:
    BorrowCheckerImpl(const TelosModule& mod, const ImportedSymbolTable* imports)
        : mod_(mod), imports_(imports), types_(build_borrow_type_tables(mod, imports)) {
        for (const auto& ext : mod.externs) {
            if (!ext.id.empty()) {
                callee_ret_types_.emplace(ext.id, canonicalize_local_type(ext.ret_type));
                extern_callee_ids_.insert(ext.id);
            }
        }
        for (const auto& fn : mod.functions) {
            if (!fn.id.empty()) {
                callee_ret_types_.emplace(fn.id, canonicalize_local_type(fn.ret_type));
            }
        }
        if (imports_ != nullptr) {
            for (const auto& [alias, view] : imports_->modules_by_alias) {
                for (const auto& fn : view.functions) {
                    if (!fn.id.empty()) {
                        callee_ret_types_.emplace(alias + "::" + fn.id, fn.ret_type);
                    }
                }
                for (const auto& g : view.globals) {
                    const std::string canon = g.owner_module + "::" + g.id;
                    if (!g.name.empty()) {
                        global_canonical_key_.emplace(alias + "::" + g.name, canon);
                    }
                    if (!g.id.empty()) {
                        global_canonical_key_.emplace(alias + "::" + g.id, canon);
                    }
                }
            }
        }
    }

    BorrowCheckResult run() {
        for (size_t i = 0; i < mod_.globals.size(); ++i) {
            const auto& g = mod_.globals[i];
            const TelosType canon_gty = canonicalize_local_type(g.type);
            if (contains_slice_type(canon_gty)) {
                diags_.push_back(make_diag(
                    "EscapingBorrow",
                    "$.globals[" + std::to_string(i) + "].type",
                    "Global '" + g.name + "' cannot contain borrowed slice type '" +
                        type_to_string(g.type) + "'",
                    "owned or copy global type without slice",
                    type_to_string(g.type)));
            }
        }
        for (size_t i = 0; i < mod_.externs.size(); ++i) {
            const auto& ext = mod_.externs[i];
            const TelosType canon_ret = canonicalize_local_type(ext.ret_type);
            if (is_borrow_kind(canon_ret.kind) || contains_slice_type(canon_ret)) {
                diags_.push_back(make_diag(
                    "EscapingBorrow",
                    "$.externs[" + std::to_string(i) + "].ret_type",
                    "Extern function '" + ext.c_name + "' cannot return borrowed/slice type '" +
                        type_to_string(ext.ret_type) + "'",
                    "owned or copy return type without slice",
                    type_to_string(ext.ret_type)));
            }
            for (size_t k = 0; k < ext.params.size(); ++k) {
                const TelosType canon_pty = canonicalize_local_type(ext.params[k].type);
                if (has_forbidden_slice_container(canon_pty)) {
                    diags_.push_back(make_diag(
                        "EscapingBorrow",
                        "$.externs[" + std::to_string(i) + "].params[" + std::to_string(k) + "].type",
                        "Extern parameter '" + ext.params[k].name +
                            "' cannot wrap borrowed slice inside box/buf/mutex/mut_ref/mut_slice",
                        "type without slice inside mutable/heap/mutex container",
                        type_to_string(ext.params[k].type)));
                }
            }
        }
        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            check_function(mod_.functions[i], "$.functions[" + std::to_string(i) + "]");
        }
        BorrowCheckResult res;
        res.ok = diags_.empty();
        res.diagnostics = std::move(diags_);
        return res;
    }

private:
    TelosType canonicalize_local_type(const TelosType& t) const {
        return canonicalize_type_with_maps(t, types_.direct_structs, types_.direct_enums);
    }

    bool contains_slice_type(const TelosType& root) const {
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
                // Fail closed: over-deep single-type trees conservatively treated as slice-bearing.
                return true;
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
                case TypeKind::FnPtr:
                case TypeKind::CondVar:
                    break;
                case TypeKind::Own:
                case TypeKind::Ref:
                case TypeKind::MutRef:
                case TypeKind::MutSlice:
                case TypeKind::Box:
                case TypeKind::Buf:
                case TypeKind::StackBuf:
                case TypeKind::Mutex:
                case TypeKind::ThreadHandle:
                case TypeKind::RwLock:
                case TypeKind::Arc:
                case TypeKind::Vec:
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
                    const auto it = types_.canonical_structs.find(t.name);
                    if (it == types_.canonical_structs.end()) {
                        // Fail closed: unresolved struct cannot safely escape into box/mutex/return.
                        return true;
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
                    const auto it = types_.canonical_enums.find(t.name);
                    if (it == types_.canonical_enums.end()) {
                        // Fail closed: unresolved enum cannot safely escape into box/mutex/return.
                        return true;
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
                    return true;
            }
        }
        return false;
    }

    bool has_forbidden_slice_container(const TelosType& root) const {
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
                return true;
            }
            const TelosType& t = *cur.ty;
            switch (t.kind) {
                case TypeKind::Box:
                case TypeKind::Buf:
                case TypeKind::StackBuf:
                case TypeKind::Mutex:
                case TypeKind::RwLock:
                case TypeKind::Arc:
                case TypeKind::Vec:
                case TypeKind::MutRef:
                case TypeKind::MutSlice:
                    if (t.elem) {
                        if (contains_slice_type(*t.elem)) {
                            return true;
                        }
                        stack.push_back(WorkItem{t.elem.get(), cur.type_depth + 1});
                    }
                    break;
                case TypeKind::Own:
                case TypeKind::Ref:
                case TypeKind::Slice:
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
                    const auto it = types_.canonical_structs.find(t.name);
                    if (it == types_.canonical_structs.end()) {
                        // Fail closed: unresolved struct cannot be proven slice-container-free.
                        return true;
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
                    const auto it = types_.canonical_enums.find(t.name);
                    if (it == types_.canonical_enums.end()) {
                        // Fail closed: unresolved enum cannot be proven slice-container-free.
                        return true;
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
                default:
                    break;
            }
        }
        return false;
    }

    bool is_copy(const TelosType& t) const {
        return is_copy_type_impl(t, types_.canonical_structs, types_.canonical_enums);
    }

    static std::optional<std::pair<size_t, VarSlot*>> lookup_var_scoped(ScopeStack& scopes,
                                                                        const std::string& name) {
        for (size_t i = scopes.size(); i > 0; --i) {
            auto found = scopes[i - 1].find(name);
            if (found != scopes[i - 1].end()) {
                return std::make_pair(i - 1, &found->second);
            }
        }
        return std::nullopt;
    }

    static std::optional<std::pair<size_t, const VarSlot*>> lookup_var_scoped_const(
        const ScopeStack& scopes,
        const std::string& name) {
        for (size_t i = scopes.size(); i > 0; --i) {
            auto found = scopes[i - 1].find(name);
            if (found != scopes[i - 1].end()) {
                return std::make_pair(i - 1, &found->second);
            }
        }
        return std::nullopt;
    }

    static VarSlot* lookup_var(ScopeStack& scopes, const std::string& name) {
        auto found = lookup_var_scoped(scopes, name);
        return found.has_value() ? found->second : nullptr;
    }

    static const VarSlot* lookup_var_const(const ScopeStack& scopes, const std::string& name) {
        auto found = lookup_var_scoped_const(scopes, name);
        return found.has_value() ? found->second : nullptr;
    }

    static std::optional<std::string> find_pinning_handle(const ScopeStack& scopes,
                                                          const VarKey& key) {
        std::vector<std::string> handles;
        for (const auto& scope : scopes) {
            for (const auto& [hname, hslot] : scope) {
                if (hslot.is_thread_handle && hslot.state != MoveState::Moved &&
                    hslot.pinned_vars.contains(key)) {
                    handles.push_back(hname);
                }
            }
        }
        if (handles.empty()) {
            return std::nullopt;
        }
        std::sort(handles.begin(), handles.end());
        return handles.front();
    }

    bool is_linear_resource(const TelosType& t) const {
        return is_linear_resource_type_impl(t, types_.canonical_structs, types_.canonical_enums);
    }

    void check_unjoined_in_scope(const ScopeMap& scope, const std::string& path) {
        std::vector<std::string> unjoined;
        std::vector<std::string> unconsumed_linear;
        for (const auto& [name, slot] : scope) {
            if (slot.is_thread_handle && slot.state != MoveState::Moved) {
                unjoined.push_back(name);
            } else if (slot.is_linear_resource && slot.state != MoveState::Moved) {
                unconsumed_linear.push_back(name);
            }
        }
        std::sort(unjoined.begin(), unjoined.end());
        for (const auto& name : unjoined) {
            diags_.push_back(make_diag(
                "UnjoinedThread",
                path,
                "Thread handle '" + name +
                    "' must be joined via join(" + name + ") on all control-flow paths before leaving scope",
                "join(" + name + ")",
                name));
        }
        std::sort(unconsumed_linear.begin(), unconsumed_linear.end());
        for (const auto& name : unconsumed_linear) {
            const auto& slot = scope.at(name);
            diags_.push_back(make_diag(
                "UnconsumedLinearValue",
                path,
                "Linear resource '" + name + "' (" + type_to_string(slot.type) +
                    ") must be consumed (passed by value or returned) before leaving scope",
                "consume or return " + name,
                name));
        }
    }

    void check_unjoined_all_scopes(const ScopeStack& scopes, const std::string& path) {
        std::vector<std::string> unjoined;
        std::vector<std::pair<std::string, std::string>> unconsumed_linear;
        for (const auto& scope : scopes) {
            for (const auto& [name, slot] : scope) {
                if (slot.is_thread_handle && slot.state != MoveState::Moved) {
                    unjoined.push_back(name);
                } else if (slot.is_linear_resource && slot.state != MoveState::Moved) {
                    unconsumed_linear.emplace_back(name, type_to_string(slot.type));
                }
            }
        }
        std::sort(unjoined.begin(), unjoined.end());
        for (const auto& name : unjoined) {
            diags_.push_back(make_diag(
                "UnjoinedThread",
                path,
                "Thread handle '" + name +
                    "' must be joined via join(" + name + ") before returning",
                "join(" + name + ")",
                name));
        }
        std::sort(unconsumed_linear.begin(), unconsumed_linear.end());
        for (const auto& [name, ty_str] : unconsumed_linear) {
            diags_.push_back(make_diag(
                "UnconsumedLinearValue",
                path,
                "Linear resource '" + name + "' (" + ty_str +
                    ") must be consumed (passed by value or returned) before returning",
                "consume or return " + name,
                name));
        }
    }

    void check_not_pinned(const ScopeStack& scopes,
                          size_t scope_idx,
                          const std::string& var_name,
                          const VarSlot& slot,
                          bool allow_sync_interior_mut,
                          const std::string& path,
                          std::string_view action_desc) {
        const VarKey key{scope_idx, var_name};
        if (const auto handle = find_pinning_handle(scopes, key); handle.has_value()) {
            if (allow_sync_interior_mut && is_sync_interior_mut_type(slot.type)) {
                return;
            }
            diags_.push_back(make_diag(
                "SpawnedBorrowConflict",
                path,
                "Cannot " + std::string(action_desc) + " variable '" + var_name +
                    "' while borrowed by unjoined thread handle '" + *handle + "'",
                "join(" + *handle + ") before mutating or moving '" + var_name + "'",
                var_name));
        }
    }

    void collect_spawn_borrowed_vars(const Expr& expr,
                                     const ScopeStack& scopes,
                                     std::set<VarKey>& out_pins,
                                     uint32_t depth) const {
        if (depth > kMaxIrDepth) return;
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Borrow> ||
                              std::is_same_v<T, Expr::BorrowMut> ||
                              std::is_same_v<T, Expr::BufAsSlice> ||
                              std::is_same_v<T, Expr::BufAsMutSlice>) {
                    if (auto found = lookup_var_scoped_const(scopes, node.var_name)) {
                        if (!found->second->is_global) {
                            out_pins.emplace(found->first, node.var_name);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    for (const auto& a : node.args) {
                        collect_spawn_borrowed_vars(a, scopes, out_pins, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    for (const auto& fv : node.field_values) {
                        collect_spawn_borrowed_vars(fv, scopes, out_pins, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand) collect_spawn_borrowed_vars(*node.operand, scopes, out_pins, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) collect_spawn_borrowed_vars(*node.lhs, scopes, out_pins, depth + 1);
                    if (node.rhs) collect_spawn_borrowed_vars(*node.rhs, scopes, out_pins, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                     std::is_same_v<T, Expr::BitCast>) {
                    if (node.operand) collect_spawn_borrowed_vars(*node.operand, scopes, out_pins, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice) collect_spawn_borrowed_vars(*node.slice, scopes, out_pins, depth + 1);
                    if (node.start) collect_spawn_borrowed_vars(*node.start, scopes, out_pins, depth + 1);
                    if (node.len) collect_spawn_borrowed_vars(*node.len, scopes, out_pins, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) collect_spawn_borrowed_vars(*node.base, scopes, out_pins, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) collect_spawn_borrowed_vars(*node.payload, scopes, out_pins, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    if (node.value) collect_spawn_borrowed_vars(*node.value, scopes, out_pins, depth + 1);
                }
            },
            expr.node);
    }

    VarKey canonical_lock_key(size_t scope_idx, const std::string& name) const {
        if (scope_idx == 0) {
            if (const auto it = global_canonical_key_.find(name); it != global_canonical_key_.end()) {
                return VarKey{0, it->second};
            }
        }
        return VarKey{scope_idx, name};
    }

    std::optional<VarKey> resolve_root_var_key(const Expr& expr,
                                               const ScopeStack& scopes,
                                               uint32_t depth = 0) const {
        if (depth > kMaxIrDepth) {
            return std::nullopt;
        }
        return std::visit(
            [&](const auto& node) -> std::optional<VarKey> {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Var>) {
                    for (size_t s = scopes.size(); s-- > 0;) {
                        if (scopes[s].contains(node.name)) {
                            return canonical_lock_key(s, node.name);
                        }
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BorrowMut>) {
                    for (size_t s = scopes.size(); s-- > 0;) {
                        if (scopes[s].contains(node.var_name)) {
                            return canonical_lock_key(s, node.var_name);
                        }
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) {
                        return resolve_root_var_key(*node.base, scopes, depth + 1);
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (node.operand) {
                        return resolve_root_var_key(*node.operand, scopes, depth + 1);
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice) {
                        return resolve_root_var_key(*node.slice, scopes, depth + 1);
                    }
                    return std::nullopt;
                } else if constexpr (std::is_same_v<T, Expr::BufAsSlice> ||
                                     std::is_same_v<T, Expr::BufAsMutSlice>) {
                    for (size_t s = scopes.size(); s-- > 0;) {
                        if (scopes[s].contains(node.var_name)) {
                            return canonical_lock_key(s, node.var_name);
                        }
                    }
                    return std::nullopt;
                } else {
                    (void)node;
                    return std::nullopt;
                }
            },
            expr.node);
    }

    void check_not_locked(size_t scope_idx,
                          const std::string& var_name,
                          const std::string& path,
                          std::string_view action) {
        if (active_locked_vars_.contains(canonical_lock_key(scope_idx, var_name))) {
            diags_.push_back(make_diag(
                "BorrowConflict",
                path,
                "Cannot " + std::string(action) + " '" + var_name +
                    "' while its mutex is locked in enclosing with_lock",
                "exit with_lock before accessing locked mutex or its container",
                var_name));
        }
    }

    void emit_depth_exceeded(const std::string& path, uint32_t depth) {
        diags_.push_back(make_diag(
            "DepthLimitExceeded",
            path,
            "Borrow checker nesting depth exceeds kMaxIrDepth (" + std::to_string(kMaxIrDepth) + ")",
            "<= " + std::to_string(kMaxIrDepth),
            std::to_string(depth),
            ErrorCode::DepthLimitExceeded));
    }

    std::optional<TelosType> lookup_field_type(const TelosType& base_ty,
                                               const std::string& field_name) const {
        const TelosType* unwrapped = &base_ty;
        while ((unwrapped->kind == TypeKind::Own ||
                unwrapped->kind == TypeKind::Box ||
                unwrapped->kind == TypeKind::Ref ||
                unwrapped->kind == TypeKind::MutRef) &&
               unwrapped->elem) {
            unwrapped = unwrapped->elem.get();
        }
        if (unwrapped->kind != TypeKind::Struct) {
            return std::nullopt;
        }
        const auto sit = types_.canonical_structs.find(unwrapped->name);
        if (sit == types_.canonical_structs.end()) {
            return std::nullopt;
        }
        for (const auto& f : sit->second.fields) {
            if (f.name == field_name) {
                return f.type;
            }
        }
        return std::nullopt;
    }

    // Pure side-effect-free type + root-chain inference for Call aliasing inspection.
    ExprCheckInfo infer_expr_readonly(const Expr& expr,
                                      const ScopeStack& scopes,
                                      uint32_t depth) const {
        if (depth > kMaxIrDepth) {
            return {};
        }
        return std::visit(
            [&](const auto& node) -> ExprCheckInfo {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return {TelosType{TypeKind::Bool}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return {TelosType{TypeKind::I32}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return {TelosType{TypeKind::I64}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                    return {TelosType{TypeKind::StrZ}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    const VarSlot* slot = lookup_var_const(scopes, node.name);
                    if (slot == nullptr) {
                        return {};
                    }
                    const bool is_ref =
                        (slot->type.kind == TypeKind::Ref || slot->type.kind == TypeKind::MutRef);
                    return {slot->type, is_ref, node.name};
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) return {};
                    const ExprCheckInfo base = infer_expr_readonly(*node.base, scopes, depth + 1);
                    if (!base.type.has_value()) return {};
                    const bool is_borrowed =
                        base.rooted_in_borrow ||
                        base.type->kind == TypeKind::Ref ||
                        base.type->kind == TypeKind::MutRef;
                    return {lookup_field_type(*base.type, node.field_name), is_borrowed, base.root_var};
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) return {};
                    const ExprCheckInfo op = infer_expr_readonly(*node.operand, scopes, depth + 1);
                    if (op.type.has_value() && op.type->elem) {
                        if (op.type->kind == TypeKind::Ref || op.type->kind == TypeKind::MutRef) {
                            return {*op.type->elem, true, std::nullopt, {}};
                        }
                        if (op.type->kind == TypeKind::Box) {
                            return {*op.type->elem, op.rooted_in_borrow, op.root_var, {}};
                        }
                    }
                    return {std::nullopt, true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (!node.slice) return {};
                    const ExprCheckInfo st = infer_expr_readonly(*node.slice, scopes, depth + 1);
                    if (st.type.has_value()) {
                        const TelosType* unwrapped = &(*st.type);
                        if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::MutRef ||
                             unwrapped->kind == TypeKind::Own) && unwrapped->elem &&
                            unwrapped->elem->kind == TypeKind::Buf) {
                            unwrapped = unwrapped->elem.get();
                        }
                        if ((unwrapped->kind == TypeKind::Slice || unwrapped->kind == TypeKind::MutSlice ||
                             unwrapped->kind == TypeKind::Buf) && unwrapped->elem) {
                            return {*unwrapped->elem, true, std::nullopt, {}};
                        }
                    }
                    return {std::nullopt, true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe> ||
                                     std::is_same_v<T, Expr::SliceLoadBe>) {
                    if (node.slice) {
                        (void)infer_expr_readonly(*node.slice, scopes, depth + 1);
                    }
                    return {node.target_type, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                    if (node.slice) {
                        (void)infer_expr_readonly(*node.slice, scopes, depth + 1);
                    }
                    return {TelosType{TypeKind::U32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VarAddrMut> ||
                                     std::is_same_v<T, Expr::RawPtrOffset> ||
                                     std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                    return {TelosType::make_handle("RawBuf"), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                    return {node.value_type, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                    return {TelosType{TypeKind::U64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                    return {TelosType::make_slice(TelosType{TypeKind::U8}), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                    return {TelosType{TypeKind::I32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                    return {TelosType{TypeKind::Bool}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                    return {TelosType{TypeKind::I64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VecReserve> ||
                                     std::is_same_v<T, Expr::VecExtendSlice>) {
                    return {TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (!node.slice) return {};
                    const ExprCheckInfo st = infer_expr_readonly(*node.slice, scopes, depth + 1);
                    if (st.type.has_value() &&
                        (st.type->kind == TypeKind::Slice || st.type->kind == TypeKind::MutSlice)) {
                        return {st.type, true, st.root_var, {}};
                    }
                    return {std::nullopt, true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                    const VarSlot* slot = lookup_var_const(scopes, node.var_name);
                    if (!slot) return {};
                    return {TelosType::make_ref(slot->type), true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                    const VarSlot* slot = lookup_var_const(scopes, node.var_name);
                    if (!slot) return {};
                    return {TelosType::make_mut_ref(slot->type), true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    return {canonicalize_local_type(TelosType::make_struct(node.type_name)),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    return {canonicalize_local_type(TelosType::make_enum(node.enum_name)),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    return {canonicalize_local_type(TelosType::make_result(node.ok_type, node.err_type)),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceLen> ||
                                     std::is_same_v<T, Expr::BufLen>) {
                    return {TelosType{TypeKind::I64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                    return {TelosType{TypeKind::U32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                    return {TelosType{TypeKind::U64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                    return {TelosType{TypeKind::F32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                    return {TelosType{TypeKind::F64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                     std::is_same_v<T, Expr::BitCast>) {
                    return {canonicalize_local_type(node.target_type), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    return {TelosType::make_result(
                                TelosType::make_box(canonicalize_local_type(node.elem_type)),
                                TelosType{TypeKind::I32}),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    return {TelosType::make_result(
                                TelosType::make_buf(canonicalize_local_type(node.elem_type)),
                                TelosType{TypeKind::I32}),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BufAsSlice>) {
                    const VarSlot* slot = lookup_var_const(scopes, node.var_name);
                    if (!slot) return {};
                    const TelosType* unwrapped = &slot->type;
                    if ((unwrapped->kind == TypeKind::Ref || unwrapped->kind == TypeKind::MutRef ||
                         unwrapped->kind == TypeKind::Own) && unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind == TypeKind::Buf && unwrapped->elem) {
                        return {TelosType::make_slice(*unwrapped->elem), true, std::nullopt, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::BufAsMutSlice>) {
                    const VarSlot* slot = lookup_var_const(scopes, node.var_name);
                    if (!slot) return {};
                    const TelosType* unwrapped = &slot->type;
                    if ((unwrapped->kind == TypeKind::MutRef || unwrapped->kind == TypeKind::Own) &&
                        unwrapped->elem) {
                        unwrapped = unwrapped->elem.get();
                    }
                    if (unwrapped->kind == TypeKind::Buf && unwrapped->elem) {
                        return {TelosType::make_mut_slice(*unwrapped->elem), true, std::nullopt, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                    return {TelosType::make_mutex(canonicalize_local_type(node.elem_type)),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                    return {TelosType::make_atomic(canonicalize_local_type(node.elem_type)),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad> ||
                                     std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if (!node.target) return {};
                    const ExprCheckInfo t = infer_expr_readonly(*node.target, scopes, depth + 1);
                    if (t.type.has_value()) {
                        const TelosType* u = &(*t.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::Atomic && u->elem) {
                            return {*u->elem, false, std::nullopt, {}};
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    return {TelosType{TypeKind::Bool}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    if (auto it = callee_ret_types_.find(node.callee_id); it != callee_ret_types_.end()) {
                        return {TelosType::make_thread_handle(it->second), false, std::nullopt, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    const VarSlot* slot = lookup_var_const(scopes, node.handle_var);
                    if (slot && slot->type.kind == TypeKind::ThreadHandle && slot->type.elem) {
                        return {*slot->type.elem, false, std::nullopt, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    if (auto it = callee_ret_types_.find(node.callee_id); it != callee_ret_types_.end()) {
                        return {it->second, false, std::nullopt, {}};
                    }
                    return {};
                } else {
                    (void)node;
                    return {};
                }
            },
            expr.node);
    }

    void collect_call_arg_uses(const Expr& expr,
                               const ScopeStack& scopes,
                               bool allow_move,
                               std::map<std::string, CallArgUseCounts>& counts,
                               uint32_t depth) const {
        if (depth > kMaxIrDepth) {
            return;
        }
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::BorrowMut> ||
                              std::is_same_v<T, Expr::BufAsMutSlice> ||
                              std::is_same_v<T, Expr::ArenaAlloc>) {
                    counts[node.var_name].mut_borrows++;
                    if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                        if (node.len) {
                            collect_call_arg_uses(*node.len, scopes, /*allow_move=*/true, counts, depth + 1);
                        }
                    }
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BufAsSlice>) {
                    counts[node.var_name].shared_borrows++;
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    const VarSlot* slot = lookup_var_const(scopes, node.name);
                    if (slot != nullptr &&
                        (slot->type.kind == TypeKind::MutRef || slot->type.kind == TypeKind::MutSlice) &&
                        allow_move) {
                        // Passing a second-class mut_ref / mut_slice to a call is an exclusive scoped reborrow.
                        counts[node.name].mut_borrows++;
                    } else {
                        counts[node.name].direct_uses++;
                        if (allow_move) {
                            counts[node.name].moving_uses++;
                        }
                    }
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand) {
                        collect_call_arg_uses(*node.operand, scopes, allow_move, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) collect_call_arg_uses(*node.lhs, scopes, allow_move, counts, depth + 1);
                    if (node.rhs) collect_call_arg_uses(*node.rhs, scopes, allow_move, counts, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    for (const auto& a : node.args) {
                        collect_call_arg_uses(a, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    for (const auto& fv : node.field_values) {
                        collect_call_arg_uses(fv, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) return;
                    collect_call_arg_uses(*node.base, scopes, /*allow_move=*/false, counts, depth + 1);
                    if (allow_move) {
                        const ExprCheckInfo info = infer_expr_readonly(expr, scopes, depth);
                        if (info.type.has_value() && !is_copy(*info.type) &&
                            !info.rooted_in_borrow && info.root_var.has_value()) {
                            counts[*info.root_var].moving_uses++;
                        }
                    }
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) {
                        collect_call_arg_uses(*node.payload, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    if (node.value) {
                        collect_call_arg_uses(*node.value, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) {
                        collect_call_arg_uses(*node.slice, scopes, /*allow_move=*/false, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (node.slice) {
                        collect_call_arg_uses(*node.slice, scopes, /*allow_move=*/false, counts, depth + 1);
                    }
                    if (node.index) {
                        collect_call_arg_uses(*node.index, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe> ||
                                     std::is_same_v<T, Expr::SliceLoadBe> ||
                                     std::is_same_v<T, Expr::SliceLoadU16>) {
                    if (node.slice) {
                        collect_call_arg_uses(*node.slice, scopes, /*allow_move=*/false, counts, depth + 1);
                    }
                    if (node.offset) {
                        collect_call_arg_uses(*node.offset, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                    if (node.operand) {
                        collect_call_arg_uses(*node.operand, scopes, /*allow_move=*/false, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                    if (node.a) collect_call_arg_uses(*node.a, scopes, /*allow_move=*/false, counts, depth + 1);
                    if (node.b) collect_call_arg_uses(*node.b, scopes, /*allow_move=*/false, counts, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                    if (node.slice) collect_call_arg_uses(*node.slice, scopes, /*allow_move=*/false, counts, depth + 1);
                    if (node.needle) collect_call_arg_uses(*node.needle, scopes, /*allow_move=*/true, counts, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                    if (node.ptr) collect_call_arg_uses(*node.ptr, scopes, /*allow_move=*/false, counts, depth + 1);
                    if (node.byte_offset) collect_call_arg_uses(*node.byte_offset, scopes, /*allow_move=*/true, counts, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> ||
                                     std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                    if (node.ptr) collect_call_arg_uses(*node.ptr, scopes, /*allow_move=*/false, counts, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                    if (node.vec) collect_call_arg_uses(*node.vec, scopes, /*allow_move=*/false, counts, depth + 1);
                    if (node.additional) collect_call_arg_uses(*node.additional, scopes, /*allow_move=*/true, counts, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                    if (node.vec) collect_call_arg_uses(*node.vec, scopes, /*allow_move=*/false, counts, depth + 1);
                    if (node.src) collect_call_arg_uses(*node.src, scopes, /*allow_move=*/false, counts, depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice) {
                        collect_call_arg_uses(*node.slice, scopes, allow_move, counts, depth + 1);
                    }
                    if (node.start) {
                        collect_call_arg_uses(*node.start, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                    if (node.len) {
                        collect_call_arg_uses(*node.len, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) return;
                    collect_call_arg_uses(*node.operand, scopes, /*allow_move=*/false, counts, depth + 1);
                    if (allow_move) {
                        const ExprCheckInfo info = infer_expr_readonly(expr, scopes, depth);
                        if (info.type.has_value() && !is_copy(*info.type) &&
                            !info.rooted_in_borrow && info.root_var.has_value()) {
                            counts[*info.root_var].moving_uses++;
                        }
                    }
                } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                     std::is_same_v<T, Expr::BitCast>) {
                    if (node.operand) {
                        collect_call_arg_uses(*node.operand, scopes, allow_move, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    if (node.value) {
                        collect_call_arg_uses(*node.value, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    if (node.len) {
                        collect_call_arg_uses(*node.len, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) {
                        collect_call_arg_uses(*node.buf, scopes, /*allow_move=*/false, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                     std::is_same_v<T, Expr::AtomicNew>) {
                    if (node.init) {
                        collect_call_arg_uses(*node.init, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (node.target) {
                        collect_call_arg_uses(*node.target, scopes, /*allow_move=*/false, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if (node.target) {
                        collect_call_arg_uses(*node.target, scopes, /*allow_move=*/false, counts, depth + 1);
                    }
                    if (node.delta) {
                        collect_call_arg_uses(*node.delta, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (node.target) {
                        collect_call_arg_uses(*node.target, scopes, /*allow_move=*/false, counts, depth + 1);
                    }
                    if (node.expected) {
                        collect_call_arg_uses(*node.expected, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                    if (node.desired) {
                        collect_call_arg_uses(*node.desired, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    for (const auto& a : node.args) {
                        collect_call_arg_uses(a, scopes, /*allow_move=*/true, counts, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    counts[node.handle_var].direct_uses++;
                    counts[node.handle_var].moving_uses++;
                }
            },
            expr.node);
    }

    void check_function(const FuncDecl& fn, const std::string& fn_path) {
        const TelosType canon_ret = canonicalize_local_type(fn.ret_type);
        if (is_borrow_kind(canon_ret.kind) || contains_slice_type(canon_ret)) {
            diags_.push_back(make_diag(
                "EscapingBorrow",
                fn_path + ".ret_type",
                "Function '" + fn.name + "' cannot return borrowed/slice type '" +
                    type_to_string(fn.ret_type) + "'",
                "owned or copy return type without slice",
                type_to_string(fn.ret_type)));
        }
        for (size_t k = 0; k < fn.params.size(); ++k) {
            const TelosType canon_pty = canonicalize_local_type(fn.params[k].type);
            if (has_forbidden_slice_container(canon_pty)) {
                diags_.push_back(make_diag(
                    "EscapingBorrow",
                    fn_path + ".params[" + std::to_string(k) + "].type",
                    "Function parameter '" + fn.params[k].name +
                        "' cannot wrap borrowed slice inside box/buf/mutex/mut_ref/mut_slice",
                    "type without slice inside mutable/heap/mutex container",
                    type_to_string(fn.params[k].type)));
            }
        }

        ScopeStack scopes;
        scopes.emplace_back();  // Scope 0: module globals (local + imported)
        for (const auto& g : mod_.globals) {
            if (!g.name.empty() && !scopes.back().contains(g.name)) {
                VarSlot gs;
                gs.type = canonicalize_local_type(g.type);
                gs.is_copy = false;
                gs.state = MoveState::Owned;
                gs.is_global = true;
                scopes.back().emplace(g.name, std::move(gs));
            }
        }
        if (imports_ != nullptr) {
            for (const auto& [alias, view] : imports_->modules_by_alias) {
                for (const auto& g : view.globals) {
                    auto insert_imported_global = [&](const std::string& key) {
                        if (!key.empty() && !scopes.back().contains(key)) {
                            VarSlot gs;
                            gs.type = g.type;
                            gs.is_copy = false;
                            gs.state = MoveState::Owned;
                            gs.is_global = true;
                            scopes.back().emplace(key, std::move(gs));
                        }
                    };
                    if (!g.name.empty()) {
                        insert_imported_global(alias + "::" + g.name);
                    }
                    if (!g.id.empty() && g.id != g.name) {
                        insert_imported_global(alias + "::" + g.id);
                    }
                }
            }
        }
        scopes.emplace_back();  // Scope 1: function params & root locals
        for (const auto& p : fn.params) {
            if (!p.name.empty() && !scopes.back().contains(p.name)) {
                VarSlot ps;
                ps.type = canonicalize_local_type(p.type);
                ps.is_copy = is_copy(ps.type);
                ps.state = MoveState::Owned;
                ps.is_thread_handle = (ps.type.kind == TypeKind::ThreadHandle);
                ps.is_linear_resource = is_linear_resource(ps.type);
                scopes.back().emplace(p.name, std::move(ps));
            }
        }

        active_locked_vars_.clear();
        const bool always_returns = check_block(fn.body, fn_path + ".body", scopes, 1);
        if (!always_returns) {
            check_unjoined_in_scope(scopes.back(), fn_path + ".body");
        }
        active_locked_vars_.clear();
    }

    bool check_block(const std::vector<Stmt>& stmts,
                     const std::string& base_path,
                     ScopeStack& scopes,
                     uint32_t depth) {
        if (depth > kMaxIrDepth) {
            emit_depth_exceeded(base_path, depth);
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
            emit_depth_exceeded(path, depth);
            return false;
        }
        return std::visit(
            [&](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    const TelosType canon_ty = canonicalize_local_type(node.type);
                    if (is_borrow_kind(canon_ty.kind) || contains_slice_type(canon_ty) ||
                        has_forbidden_slice_container(canon_ty)) {
                        diags_.push_back(make_diag(
                            "EscapingBorrow",
                            path + ".type",
                            "Local variable '" + node.name + "' cannot store borrowed/slice type '" +
                                type_to_string(node.type) +
                                "' (borrows and slices are second-class)",
                            "owned or copy local variable type without slice",
                            type_to_string(node.type)));
                    }
                    ExprCheckInfo init_info;
                    if (node.init.has_value()) {
                        const bool allow_spawn = (canon_ty.kind == TypeKind::ThreadHandle);
                        init_info = check_expr(*node.init, path + ".init", scopes,
                                               /*allow_move=*/true, depth + 1,
                                               /*allow_buf_as_slice=*/false,
                                               /*allow_spawn_binding=*/allow_spawn);
                    }
                    if (!node.name.empty()) {
                        VarSlot slot;
                        slot.type = canon_ty;
                        slot.is_copy = is_copy(canon_ty);
                        slot.is_thread_handle = (canon_ty.kind == TypeKind::ThreadHandle);
                        slot.is_linear_resource = is_linear_resource(canon_ty);
                        if (slot.is_thread_handle || slot.is_linear_resource) {
                            slot.state = node.init.has_value() ? MoveState::Owned : MoveState::Moved;
                            if (slot.is_thread_handle) {
                                slot.pinned_vars = std::move(init_info.spawn_pins);
                            }
                        } else {
                            slot.state = MoveState::Owned;
                        }
                        scopes.back().insert_or_assign(node.name, std::move(slot));
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    bool allow_spawn = false;
                    if (auto found_pre = lookup_var_scoped(scopes, node.name)) {
                        allow_spawn = (!found_pre->second->is_global &&
                                       found_pre->second->is_thread_handle);
                    }
                    const ExprCheckInfo val_info =
                        check_expr(node.value, path + ".value", scopes, /*allow_move=*/true,
                                   depth + 1, /*allow_buf_as_slice=*/false,
                                   /*allow_spawn_binding=*/allow_spawn);
                    if (auto found = lookup_var_scoped(scopes, node.name)) {
                        const size_t sidx = found->first;
                        VarSlot* slot = found->second;
                        if (is_borrow_kind(slot->type.kind) || contains_slice_type(slot->type)) {
                            diags_.push_back(make_diag(
                                "EscapingBorrow",
                                path + ".name",
                                "Cannot rebind scoped borrow/slice variable '" + node.name +
                                    "' via assignment",
                                "non-borrow assignable variable",
                                type_to_string(slot->type)));
                        } else if (slot->is_global) {
                            diags_.push_back(make_diag(
                                "CannotAssignGlobal",
                                path + ".name",
                                "Cannot reassign module global '" + node.name + "'",
                                "local variable",
                                node.name));
                        } else {
                            check_not_locked(sidx, node.name, path + ".name", "reassign");
                            check_not_pinned(scopes, sidx, node.name, *slot,
                                             /*allow_sync_interior_mut=*/false, path + ".name",
                                             "reassign");
                            if (slot->is_thread_handle) {
                                if (slot->state != MoveState::Moved) {
                                    diags_.push_back(make_diag(
                                        "UnjoinedThread",
                                        path + ".name",
                                        "Cannot overwrite unjoined thread handle '" + node.name +
                                            "'; call join(" + node.name + ") first",
                                        "join(" + node.name + ")",
                                        node.name));
                                }
                                slot->state = MoveState::Owned;
                                slot->pinned_vars = val_info.spawn_pins;
                            } else if (slot->is_linear_resource) {
                                if (slot->state != MoveState::Moved) {
                                    diags_.push_back(make_diag(
                                        "UnconsumedLinearValue",
                                        path + ".name",
                                        "Cannot overwrite unconsumed linear resource '" + node.name +
                                            "' (" + type_to_string(slot->type) + "); consume it first",
                                        "consume " + node.name + " before reassignment",
                                        node.name));
                                }
                                slot->state = MoveState::Owned;
                            } else {
                                slot->state = MoveState::Owned;
                            }
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                    // Evaluate RHS first so moving the receiver inside RHS is caught as UseAfterMove!
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    if (auto found = lookup_var_scoped(scopes, node.var_name)) {
                        const size_t sidx = found->first;
                        VarSlot* slot = found->second;
                        if (!slot->is_copy && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path + ".var_name",
                                "Cannot mutate field '" + node.field_name + "' on moved variable '" +
                                    node.var_name + "'",
                                "owned variable",
                                node.var_name));
                        } else {
                            check_not_locked(sidx, node.var_name, path + ".var_name",
                                             "mutate field on");
                            check_not_pinned(scopes, sidx, node.var_name, *slot,
                                             /*allow_sync_interior_mut=*/false, path + ".var_name",
                                             "mutate field on");
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                    // Evaluate RHS first so moving the mut_ref/box receiver inside RHS is caught!
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    if (auto found = lookup_var_scoped(scopes, node.var_name)) {
                        const size_t sidx = found->first;
                        VarSlot* slot = found->second;
                        if (!slot->is_copy && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path + ".var_name",
                                "Cannot deref-assign through moved variable '" + node.var_name + "'",
                                "owned mut_ref/box variable",
                                node.var_name));
                        } else {
                            check_not_locked(sidx, node.var_name, path + ".var_name",
                                             "deref-assign");
                            check_not_pinned(scopes, sidx, node.var_name, *slot,
                                             /*allow_sync_interior_mut=*/false, path + ".var_name",
                                             "deref-assign");
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    (void)check_expr(node.index, path + ".index", scopes, /*allow_move=*/true, depth + 1);
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    if (auto found = lookup_var_scoped(scopes, node.var_name)) {
                        const size_t sidx = found->first;
                        VarSlot* slot = found->second;
                        if (!slot->is_copy && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path + ".var_name",
                                "Cannot slice_set on moved variable '" + node.var_name + "'",
                                "owned mut_slice/buf variable",
                                node.var_name));
                        } else {
                            check_not_locked(sidx, node.var_name, path + ".var_name",
                                             "mutate element of");
                            check_not_pinned(scopes, sidx, node.var_name, *slot,
                                             /*allow_sync_interior_mut=*/false, path + ".var_name",
                                             "mutate element of");
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                    if (auto found = lookup_var_scoped(scopes, node.var_name)) {
                        const size_t sidx = found->first;
                        VarSlot* slot = found->second;
                        if (!slot->is_copy && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path + ".var_name",
                                "Cannot arena_reset moved arena '" + node.var_name + "'",
                                "owned arena variable",
                                node.var_name));
                        } else {
                            check_not_locked(sidx, node.var_name, path + ".var_name", "reset");
                            check_not_pinned(scopes, sidx, node.var_name, *slot,
                                             /*allow_sync_interior_mut=*/false, path + ".var_name",
                                             "reset");
                            // Reject arena_reset while any in-scope slice borrows from this arena!
                            for (const auto& sc : scopes) {
                                for (const auto& [bname, bslot] : sc) {
                                    if (bslot.arena_origin.has_value() &&
                                        *bslot.arena_origin == node.var_name) {
                                        diags_.push_back(make_diag(
                                            "ArenaResetWhileBorrowed",
                                            path + ".var_name",
                                            "Cannot reset arena '" + node.var_name +
                                                "' while borrowed slice '" + bname + "' is still live in scope",
                                            "exit slice borrow scope before arena_reset",
                                            node.var_name));
                                    }
                                }
                            }
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe> ||
                                     std::is_same_v<T, Stmt::SliceStoreBe> ||
                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                    (void)check_expr(node.offset, path + ".offset", scopes, /*allow_move=*/true, depth + 1);
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    if (auto found = lookup_var_scoped(scopes, node.var_name)) {
                        const size_t sidx = found->first;
                        VarSlot* slot = found->second;
                        if (!slot->is_copy && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path + ".var_name",
                                "Cannot slice_store_le on moved variable '" + node.var_name + "'",
                                "owned mut_slice/buf variable",
                                node.var_name));
                        } else {
                            check_not_locked(sidx, node.var_name, path + ".var_name",
                                             "mutate element of");
                            check_not_pinned(scopes, sidx, node.var_name, *slot,
                                             /*allow_sync_interior_mut=*/false, path + ".var_name",
                                             "mutate element of");
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    // Check dst and src with allow_move=false so both remain usable afterwards and
                    // intra-buffer mut_slice->mut_slice self-copy (lowered to llvm.memmove) is allowed.
                    // If src is an immutable slice<u8> (lowered to llvm.memcpy), reject aliasing with
                    // dst's backing buffer (e.g. buf_as_mut_slice(b) + buf_as_slice(b)).
                    const ExprCheckInfo src_ro = infer_expr_readonly(node.src, scopes, depth + 1);
                    if (src_ro.type.has_value() && src_ro.type->kind == TypeKind::Slice) {
                        std::map<std::string, CallArgUseCounts> use_counts;
                        collect_call_arg_uses(node.dst, scopes, /*allow_move=*/false, use_counts, depth + 1);
                        collect_call_arg_uses(node.src, scopes, /*allow_move=*/false, use_counts, depth + 1);
                        for (const auto& [vname, c] : use_counts) {
                            if (c.mut_borrows >= 1 && (c.shared_borrows >= 1 || c.direct_uses >= 1)) {
                                diags_.push_back(make_diag(
                                    "BorrowConflict",
                                    path,
                                    "Aliasing conflict on variable '" + vname +
                                        "' in slice_copy with immutable slice<u8> src (use mut_slice<u8> src for intra-buffer memmove)",
                                    "non-aliasing slice<u8> src or mut_slice<u8> src",
                                    vname));
                            }
                        }
                    }
                    (void)check_expr(node.dst, path + ".dst", scopes, /*allow_move=*/false, depth + 1,
                                     /*allow_buf_as_slice=*/true);
                    (void)check_expr(node.dst_ofs, path + ".dst_ofs", scopes, /*allow_move=*/true, depth + 1);
                    (void)check_expr(node.src, path + ".src", scopes, /*allow_move=*/false, depth + 1,
                                     /*allow_buf_as_slice=*/true);
                    (void)check_expr(node.src_ofs, path + ".src_ofs", scopes, /*allow_move=*/true, depth + 1);
                    (void)check_expr(node.len, path + ".len", scopes, /*allow_move=*/true, depth + 1);
                    if (const auto root_key = resolve_root_var_key(node.dst, scopes)) {
                        if (auto found = lookup_var_scoped(scopes, root_key->second)) {
                            check_not_locked(found->first, root_key->second, path + ".dst",
                                             "copy into");
                            check_not_pinned(scopes, found->first, root_key->second, *found->second,
                                             /*allow_sync_interior_mut=*/false, path + ".dst",
                                             "copy into");
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    (void)check_expr(node.target, path + ".target", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    const std::optional<VarKey> locked_key =
                        resolve_root_var_key(node.mutex_expr, scopes);
                    const bool already_locked =
                        locked_key.has_value() && active_locked_vars_.contains(*locked_key);
                    if (already_locked) {
                        diags_.push_back(make_diag(
                            "BorrowConflict",
                            path + ".mutex_expr",
                            "Cannot re-entrantly lock mutex '" + locked_key->second +
                                "' while it is already locked in an enclosing with_lock",
                            "non-reentrant lock acquisition",
                            locked_key->second));
                    }
                    const ExprCheckInfo mtx_info =
                        check_expr(node.mutex_expr, path + ".mutex_expr", scopes,
                                   /*allow_move=*/false, depth + 1);
                    std::optional<TelosType> inner_ty;
                    if (mtx_info.type.has_value()) {
                        const TelosType* u = &(*mtx_info.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::Mutex && u->elem) {
                            inner_ty = *u->elem;
                        }
                    }
                    const bool inserted_lock =
                        !already_locked && locked_key.has_value() &&
                        active_locked_vars_.insert(*locked_key).second;
                    scopes.emplace_back();
                    if (inner_ty.has_value() && !node.guard_name.empty()) {
                        VarSlot gs;
                        gs.type = TelosType::make_mut_ref(*inner_ty);
                        gs.is_copy = false;
                        gs.state = MoveState::Owned;
                        scopes.back().emplace(node.guard_name, std::move(gs));
                    }
                    const bool body_ret = check_block(node.body, path + ".body", scopes, depth + 1);
                    if (!body_ret) {
                        check_unjoined_in_scope(scopes.back(), path + ".body");
                    }
                    scopes.pop_back();
                    if (inserted_lock) {
                        active_locked_vars_.erase(*locked_key);
                    }
                    return body_ret;
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    (void)check_expr(node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.index, path + ".index", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    (void)check_expr(node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    (void)check_expr(node.ptr, path + ".ptr", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    (void)check_expr(node.dst, path + ".dst", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    (void)check_expr(node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.new_len, path + ".new_len", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    (void)check_expr(node.ns, path + ".ns", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    (void)check_expr(node.ptr, path + ".ptr", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    (void)check_expr(node.condvar, path + ".condvar", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.mutex, path + ".mutex", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    (void)check_expr(node.condvar, path + ".condvar", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    constexpr bool is_write = std::is_same_v<T, Stmt::WithWriteLock>;
                    const std::optional<VarKey> locked_key =
                        resolve_root_var_key(node.rwlock_expr, scopes);
                    const bool already_locked =
                        locked_key.has_value() && active_locked_vars_.contains(*locked_key);
                    if (already_locked && is_write) {
                        diags_.push_back(make_diag(
                            "BorrowConflict",
                            path + ".rwlock_expr",
                            "Cannot acquire write lock on rwlock '" + locked_key->second +
                                "' while it is already locked in an enclosing lock scope",
                            "non-reentrant write lock acquisition",
                            locked_key->second));
                    }
                    const ExprCheckInfo rw_info =
                        check_expr(node.rwlock_expr, path + ".rwlock_expr", scopes,
                                   /*allow_move=*/false, depth + 1);
                    std::optional<TelosType> inner_ty;
                    if (rw_info.type.has_value()) {
                        const TelosType* u = &(*rw_info.type);
                        while ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own ||
                                u->kind == TypeKind::Arc) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::RwLock && u->elem) {
                            inner_ty = *u->elem;
                        }
                    }
                    const bool inserted_lock =
                        !already_locked && locked_key.has_value() &&
                        active_locked_vars_.insert(*locked_key).second;
                    scopes.emplace_back();
                    if (inner_ty.has_value() && !node.guard_name.empty()) {
                        VarSlot gs;
                        gs.type = is_write ? TelosType::make_mut_ref(*inner_ty)
                                           : TelosType::make_ref(*inner_ty);
                        gs.is_copy = !is_write;
                        gs.state = MoveState::Owned;
                        scopes.back().emplace(node.guard_name, std::move(gs));
                    }
                    const bool body_ret = check_block(node.body, path + ".body", scopes, depth + 1);
                    if (!body_ret) {
                        check_unjoined_in_scope(scopes.back(), path + ".body");
                    }
                    scopes.pop_back();
                    if (inserted_lock) {
                        active_locked_vars_.erase(*locked_key);
                    }
                    return body_ret;
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    (void)check_expr(node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.index, path + ".index", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    (void)check_expr(node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    (void)check_expr(node.ptr, path + ".ptr", scopes, /*allow_move=*/false, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    (void)check_expr(node.dst, path + ".dst", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    (void)check_expr(node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    (void)check_expr(node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    (void)check_expr(node.new_len, path + ".new_len", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    (void)check_expr(node.ns, path + ".ns", scopes, /*allow_move=*/true, depth + 1);
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    const ExprCheckInfo info =
                        check_expr(node.expr, path + ".expr", scopes, /*allow_move=*/true, depth + 1);
                    if (!std::holds_alternative<Expr::Spawn>(node.expr.node) &&
                        info.type.has_value() && info.type->kind == TypeKind::ThreadHandle) {
                        diags_.push_back(make_diag(
                            "UnjoinedThread",
                            path + ".expr",
                            "Discarded thread_handle from spawn expression without binding and calling join",
                            "let t = spawn(...); join(t)",
                            type_to_string(*info.type)));
                    } else if (info.type.has_value() && is_linear_resource(*info.type)) {
                        diags_.push_back(make_diag(
                            "UnconsumedLinearValue",
                            path + ".expr",
                            "Discarded linear resource expression of type '" +
                                type_to_string(*info.type) + "' without consuming it",
                            "bind and consume linear resource",
                            type_to_string(*info.type)));
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) {
                        const ExprCheckInfo rinfo = check_expr(*node.value, path + ".value", scopes,
                                                               /*allow_move=*/true, depth + 1);
                        if (rinfo.rooted_in_borrow && rinfo.type.has_value() &&
                            (rinfo.type->kind == TypeKind::Slice || rinfo.type->kind == TypeKind::MutSlice)) {
                            diags_.push_back(make_diag(
                                "EscapingStackBorrow",
                                path + ".value",
                                "Cannot return borrowed slice view referencing local stack/buffer storage",
                                "owned value or parameter-backed slice",
                                type_to_string(*rinfo.type)));
                        }
                    }
                    check_unjoined_all_scopes(scopes, path);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    (void)check_expr(node.cond, path + ".cond", scopes, /*allow_move=*/true, depth + 1);
                    const size_t base_scopes = scopes.size();

                    ScopeStack then_scopes = scopes;
                    then_scopes.emplace_back();
                    const bool then_ret =
                        check_block(node.then_body, path + ".then_body", then_scopes, depth + 1);
                    if (!then_ret) {
                        check_unjoined_in_scope(then_scopes.back(), path + ".then_body");
                    }
                    then_scopes.pop_back();

                    ScopeStack else_scopes = scopes;
                    else_scopes.emplace_back();
                    const bool else_ret =
                        check_block(node.else_body, path + ".else_body", else_scopes, depth + 1);
                    if (!else_ret) {
                        check_unjoined_in_scope(else_scopes.back(), path + ".else_body");
                    }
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
                            const auto& ts = then_scopes[s].at(name);
                            const auto& es = else_scopes[s].at(name);
                            slot.state = join_move_state(ts.state, es.state);
                            if (slot.is_linear_resource && ts.state != es.state) {
                                diags_.push_back(make_diag(
                                    "LinearBranchMismatch",
                                    path,
                                    "Linear resource '" + name + "' (" + type_to_string(slot.type) +
                                        ") is consumed on one branch of 'if' but left live on the other",
                                    "consume '" + name + "' on both branches or neither",
                                    name));
                            }
                            if (slot.is_thread_handle) {
                                if (slot.state == MoveState::Moved) {
                                    slot.pinned_vars.clear();
                                } else {
                                    slot.pinned_vars = ts.pinned_vars;
                                    slot.pinned_vars.insert(es.pinned_vars.begin(), es.pinned_vars.end());
                                }
                            }
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    const ExprCheckInfo sc_info =
                        check_expr(node.scrutinee, path + ".scrutinee", scopes, /*allow_move=*/true, depth + 1);
                    const auto& sc_ty = sc_info.type;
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
                                if (auto eit = types_.canonical_enums.find(sc_ty->name);
                                    eit != types_.canonical_enums.end()) {
                                    for (const auto& v : eit->second.variants) {
                                        if (v.name == arm.variant_name && v.payload.has_value()) {
                                            payload_ty = *v.payload;
                                            break;
                                        }
                                    }
                                }
                            }
                            if (payload_ty.has_value()) {
                                VarSlot bs;
                                bs.type = *payload_ty;
                                bs.is_copy = is_copy(*payload_ty);
                                bs.state = MoveState::Owned;
                                bs.is_thread_handle = (payload_ty->kind == TypeKind::ThreadHandle);
                                bs.is_linear_resource = is_linear_resource(*payload_ty);
                                if (arm.variant_name == "Ok" && sc_info.rooted_in_borrow &&
                                    sc_info.root_var.has_value() &&
                                    (payload_ty->kind == TypeKind::Slice ||
                                     payload_ty->kind == TypeKind::MutSlice)) {
                                    bs.arena_origin = sc_info.root_var;
                                }
                                arm_scopes.back().emplace(*arm.bind_name, std::move(bs));
                            }
                        }

                        const bool arm_ret =
                            check_block(arm.body, apath + ".body", arm_scopes, depth + 1);
                        if (!arm_ret) {
                            check_unjoined_in_scope(arm_scopes.back(), apath + ".body");
                        }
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
                                std::set<VarKey> merged_pins = fallthrough_arms[0][s].at(name).pinned_vars;
                                for (size_t k = 1; k < fallthrough_arms.size(); ++k) {
                                    const auto& arm_slot = fallthrough_arms[k][s].at(name);
                                    joined = join_move_state(joined, arm_slot.state);
                                    merged_pins.insert(arm_slot.pinned_vars.begin(),
                                                       arm_slot.pinned_vars.end());
                                }
                                slot.state = joined;
                                if (slot.is_linear_resource && joined == MoveState::MaybeMoved) {
                                    diags_.push_back(make_diag(
                                        "LinearBranchMismatch",
                                        path,
                                        "Linear resource '" + name + "' (" + type_to_string(slot.type) +
                                            ") is consumed inconsistently across 'match' arms",
                                        "consume '" + name + "' on all fallthrough arms or none",
                                        name));
                                }
                                if (slot.is_thread_handle) {
                                    if (slot.state == MoveState::Moved) {
                                        slot.pinned_vars.clear();
                                    } else {
                                        slot.pinned_vars = std::move(merged_pins);
                                    }
                                }
                            }
                        }
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    const size_t base_scopes = scopes.size();
                    const ScopeStack pre_loop_scopes = scopes;

                    // Compute upper bound for Kleene fixpoint over outer ThreadHandle pinned_vars.
                    size_t total_vars = 0;
                    size_t total_handles = 0;
                    for (const auto& sc : pre_loop_scopes) {
                        total_vars += sc.size();
                        for (const auto& [_, slot] : sc) {
                            if (slot.is_thread_handle) {
                                total_handles++;
                            }
                        }
                    }
                    const size_t max_iters =
                        std::min<size_t>(1024, std::max<size_t>(2, total_handles * total_vars + 2));

                    ScopeStack loop_head_scopes = pre_loop_scopes;
                    ScopeStack final_cond_scopes;
                    ScopeStack final_body_scopes;
                    bool body_always_returns = false;

                    for (size_t iter = 0; iter < max_iters; ++iter) {
                        const size_t diag_checkpoint = diags_.size();

                        ScopeStack cond_scopes = loop_head_scopes;
                        (void)check_expr(node.cond, path + ".cond", cond_scopes,
                                         /*allow_move=*/true, depth + 1);

                        ScopeStack body_scopes = cond_scopes;
                        body_scopes.emplace_back();
                        body_always_returns =
                            check_block(node.body, path + ".body", body_scopes, depth + 1);
                        if (!body_always_returns) {
                            check_unjoined_in_scope(body_scopes.back(), path + ".body");
                        }
                        body_scopes.pop_back();

                        bool pins_grew = false;
                        if (!body_always_returns) {
                            for (size_t s = 0; s < base_scopes; ++s) {
                                for (auto& [name, head_slot] : loop_head_scopes[s]) {
                                    if (!head_slot.is_thread_handle) {
                                        continue;
                                    }
                                    const auto& post_slot = body_scopes[s].at(name);
                                    if (post_slot.state != MoveState::Moved) {
                                        const size_t before = head_slot.pinned_vars.size();
                                        head_slot.pinned_vars.insert(post_slot.pinned_vars.begin(),
                                                                     post_slot.pinned_vars.end());
                                        if (head_slot.pinned_vars.size() > before) {
                                            pins_grew = true;
                                        }
                                        const MoveState next_state =
                                            join_move_state(head_slot.state, post_slot.state);
                                        if (next_state != head_slot.state) {
                                            head_slot.state = next_state;
                                            pins_grew = true;
                                        }
                                    }
                                }
                            }
                        }

                        if (!pins_grew || iter + 1 == max_iters) {
                            final_cond_scopes = std::move(cond_scopes);
                            final_body_scopes = std::move(body_scopes);
                            break;
                        }
                        // Suppress intermediate non-converged pass diagnostics and re-run with grown pins.
                        diags_.resize(diag_checkpoint);
                    }

                    scopes = std::move(final_cond_scopes);

                    if (!body_always_returns) {
                        std::vector<std::string> loop_moved;
                        std::vector<std::string> loop_unjoined;
                        std::vector<std::string> loop_unconsumed_linear;
                        for (size_t s = 0; s < base_scopes; ++s) {
                            for (const auto& [name, pre_slot] : pre_loop_scopes[s]) {
                                const auto& post_slot = final_body_scopes[s].at(name);
                                if (pre_slot.is_thread_handle && pre_slot.state == MoveState::Moved &&
                                    post_slot.state != MoveState::Moved) {
                                    loop_unjoined.push_back(name);
                                }
                                if (pre_slot.is_linear_resource && pre_slot.state == MoveState::Moved &&
                                    post_slot.state != MoveState::Moved) {
                                    loop_unconsumed_linear.push_back(name);
                                }
                                if (!pre_slot.is_copy && pre_slot.state == MoveState::Owned) {
                                    if (post_slot.state != MoveState::Owned) {
                                        loop_moved.push_back(name);
                                    }
                                }
                            }
                        }
                        std::sort(loop_unjoined.begin(), loop_unjoined.end());
                        for (const auto& name : loop_unjoined) {
                            diags_.push_back(make_diag(
                                "UnjoinedThread",
                                path,
                                "Thread handle '" + name +
                                    "' is spawned inside loop without joining before loop back-edge",
                                "join(" + name + ") inside loop body",
                                name));
                        }
                        std::sort(loop_unconsumed_linear.begin(), loop_unconsumed_linear.end());
                        for (const auto& name : loop_unconsumed_linear) {
                            diags_.push_back(make_diag(
                                "UnconsumedLinearValue",
                                path,
                                "Linear resource '" + name +
                                    "' is re-acquired inside loop without consuming before loop back-edge",
                                "consume '" + name + "' inside loop body",
                                name));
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
                        for (size_t s = 0; s < base_scopes; ++s) {
                            for (auto& [name, slot] : scopes[s]) {
                                const auto& post_slot = final_body_scopes[s].at(name);
                                slot.state = join_move_state(slot.state, post_slot.state);
                                if (slot.is_thread_handle && slot.state != MoveState::Moved) {
                                    slot.pinned_vars.insert(post_slot.pinned_vars.begin(),
                                                            post_slot.pinned_vars.end());
                                }
                            }
                        }
                    }
                    return false;
                }
            },
            stmt.node);
    }

    ExprCheckInfo check_expr(const Expr& expr,
                             const std::string& path,
                             ScopeStack& scopes,
                             bool allow_move,
                             uint32_t depth,
                             bool allow_buf_as_slice = false,
                             bool allow_spawn_binding = false) {
        if (depth > kMaxIrDepth) {
            emit_depth_exceeded(path, depth);
            return {};
        }
        return std::visit(
            [&](const auto& node) -> ExprCheckInfo {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return {TelosType{TypeKind::Bool}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return {TelosType{TypeKind::I32}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return {TelosType{TypeKind::I64}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                    return {TelosType{TypeKind::StrZ}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    auto found = lookup_var_scoped(scopes, node.name);
                    if (!found.has_value()) {
                        return {};
                    }
                    const size_t sidx = found->first;
                    VarSlot* slot = found->second;
                    if (slot->is_thread_handle) {
                        diags_.push_back(make_diag(
                            "InvalidThreadHandleUsage",
                            path,
                            "Cannot move or read thread_handle '" + node.name +
                                "' directly; consume it exclusively via join(" + node.name + ")",
                            "join(" + node.name + ")",
                            node.name));
                        return {slot->type, false, node.name, {}};
                    }
                    if (!slot->is_copy) {
                        if (slot->is_global) {
                            if (allow_move) {
                                diags_.push_back(make_diag(
                                    "CannotMoveGlobal",
                                    path,
                                    "Cannot move module global '" + node.name +
                                        "' by value; use borrow(" + node.name + "), with_lock, or atomic operations",
                                    "borrow or synchronized access",
                                    node.name));
                            }
                        } else if (slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path,
                                "Use of moved affine variable '" + node.name + "'",
                                "owned (unmoved) variable",
                                node.name));
                        } else if (allow_move) {
                            check_not_locked(sidx, node.name, path, "move");
                            check_not_pinned(scopes, sidx, node.name, *slot,
                                             /*allow_sync_interior_mut=*/false, path, "move");
                            slot->state = MoveState::Moved;
                        }
                    }
                    const bool is_ref =
                        (slot->type.kind == TypeKind::Ref || slot->type.kind == TypeKind::MutRef ||
                         slot->arena_origin.has_value());
                    return {slot->type, is_ref, slot->arena_origin.value_or(node.name), {}};
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) return {};
                    const ExprCheckInfo op =
                        check_expr(*node.operand, path + ".operand", scopes, allow_move, depth + 1);
                    if (node.op == UnaryOp::Not) {
                        return {TelosType{TypeKind::Bool}, false, std::nullopt};
                    }
                    return {op.type, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    ExprCheckInfo lhs;
                    if (node.lhs) {
                        lhs = check_expr(*node.lhs, path + ".lhs", scopes, allow_move, depth + 1);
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
                            return {TelosType{TypeKind::Bool}, false, std::nullopt};
                        default:
                            return {lhs.type, false, std::nullopt};
                    }
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    // Scoped Aliasing Exclusivity Law across all arguments of this call
                    std::map<std::string, CallArgUseCounts> use_counts;
                    for (const auto& arg : node.args) {
                        collect_call_arg_uses(arg, scopes, /*allow_move=*/true, use_counts, depth + 1);
                    }
                    for (const auto& [vname, c] : use_counts) {
                        const VarSlot* slot = lookup_var_const(scopes, vname);
                        const bool is_affine = (slot != nullptr && !slot->is_copy);
                        const bool mut_conflict =
                            c.mut_borrows > 1 ||
                            (c.mut_borrows >= 1 && (c.shared_borrows >= 1 || c.direct_uses >= 1));
                        const bool shared_move_conflict =
                            is_affine && c.shared_borrows >= 1 && c.moving_uses >= 1;
                        if (mut_conflict || shared_move_conflict) {
                            diags_.push_back(make_diag(
                                "BorrowConflict",
                                path,
                                "Aliasing conflict on variable '" + vname + "' in call to '" +
                                    node.callee_id + "'",
                                "non-conflicting borrows/moves",
                                vname));
                        }
                    }

                    const bool is_telos_callee = !extern_callee_ids_.contains(node.callee_id);
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        bool arg_allow_move = true;
                        if (is_telos_callee) {
                            if (const auto* av = std::get_if<Expr::Var>(&node.args[i].node)) {
                                const VarSlot* slot = lookup_var_const(scopes, av->name);
                                if (slot != nullptr &&
                                    (slot->type.kind == TypeKind::MutRef ||
                                     slot->type.kind == TypeKind::MutSlice)) {
                                    // Second-class mut_ref/mut_slice is scoped-reborrowed across verified
                                    // Telos calls (disjointness enforced above via mut_borrows exclusivity).
                                    arg_allow_move = false;
                                }
                            }
                        }
                        (void)check_expr(
                            node.args[i],
                            path + ".args[" + std::to_string(i) + "]",
                            scopes,
                            arg_allow_move,
                            depth + 1,
                            /*allow_buf_as_slice=*/true);
                    }
                    const auto it = callee_ret_types_.find(node.callee_id);
                    if (it != callee_ret_types_.end()) {
                        return {it->second, false, std::nullopt};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    for (size_t i = 0; i < node.field_values.size(); ++i) {
                        (void)check_expr(
                            node.field_values[i],
                            path + ".field_values[" + std::to_string(i) + "]",
                            scopes,
                            /*allow_move=*/true,
                            depth + 1);
                    }
                    return {canonicalize_local_type(TelosType::make_struct(node.type_name)),
                            false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) return {};
                    // Always evaluate intermediate base without moving so Copy-leaf projection
                    // through ref<Outer> (e.g., r.box.x) succeeds cleanly, and move/MoveOutOfBorrow
                    // is checked precisely at the final leaf when allow_move == true.
                    const ExprCheckInfo base =
                        check_expr(*node.base, path + ".base", scopes, /*allow_move=*/false, depth + 1);
                    if (!base.type.has_value()) {
                        return {};
                    }
                    const bool is_borrowed =
                        base.rooted_in_borrow ||
                        base.type->kind == TypeKind::Ref ||
                        base.type->kind == TypeKind::MutRef;
                    const auto field_ty = lookup_field_type(*base.type, node.field_name);
                    if (allow_move && field_ty.has_value() && !is_copy(*field_ty)) {
                        if (is_borrowed) {
                            diags_.push_back(make_diag(
                                "MoveOutOfBorrow",
                                path,
                                "Cannot move non-Copy field '" + node.field_name +
                                    "' out of borrowed reference",
                                "Copy field type",
                                type_to_string(*field_ty)));
                        } else if (base.root_var.has_value()) {
                            if (auto found = lookup_var_scoped(scopes, *base.root_var)) {
                                check_not_locked(found->first, *base.root_var, path,
                                                 "move field out of");
                                check_not_pinned(scopes, found->first, *base.root_var, *found->second,
                                                 /*allow_sync_interior_mut=*/false, path, "move field out of");
                                if (!found->second->is_copy) {
                                    found->second->state = MoveState::Moved;
                                }
                            }
                        }
                    }
                    return {field_ty, is_borrowed, base.root_var};
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) {
                        (void)check_expr(
                            *node.payload, path + ".payload", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {canonicalize_local_type(TelosType::make_enum(node.enum_name)),
                            false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    if (node.value) {
                        (void)check_expr(
                            *node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {canonicalize_local_type(TelosType::make_result(node.ok_type, node.err_type)),
                            false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) {
                        (void)check_expr(
                            *node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1,
                            /*allow_buf_as_slice=*/true);
                    }
                    return {TelosType{TypeKind::I64}, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    if (node.slice) {
                        (void)check_expr(
                            *node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1,
                            /*allow_buf_as_slice=*/true);
                    }
                    if (node.offset) {
                        (void)check_expr(
                            *node.offset, path + ".offset", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {node.target_type, false, std::nullopt};
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    ExprCheckInfo sty;
                    if (node.slice) {
                        sty = check_expr(
                            *node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1,
                            /*allow_buf_as_slice=*/true);
                    }
                    if (node.index) {
                        (void)check_expr(
                            *node.index, path + ".index", scopes, /*allow_move=*/true, depth + 1);
                    }
                    if (sty.type.has_value()) {
                        const TelosType* u = &(*sty.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef ||
                             u->kind == TypeKind::Own) && u->elem &&
                            u->elem->kind == TypeKind::Buf) {
                            u = u->elem.get();
                        }
                        if ((u->kind == TypeKind::Slice || u->kind == TypeKind::MutSlice ||
                             u->kind == TypeKind::Buf) && u->elem) {
                            if (allow_move && !is_copy(*u->elem)) {
                                diags_.push_back(make_diag(
                                    "MoveOutOfBorrow",
                                    path,
                                    "Cannot move non-Copy element out of slice/buf",
                                    "Copy element type",
                                    type_to_string(*u->elem)));
                            }
                            return {*u->elem, true, std::nullopt, {}};
                        }
                    }
                    return {std::nullopt, true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    ExprCheckInfo sty;
                    if (node.slice) {
                        sty = check_expr(*node.slice, path + ".slice", scopes, allow_move,
                                         depth + 1, allow_buf_as_slice);
                    }
                    if (node.start) {
                        (void)check_expr(*node.start, path + ".start", scopes, /*allow_move=*/true,
                                         depth + 1);
                    }
                    if (node.len) {
                        (void)check_expr(*node.len, path + ".len", scopes, /*allow_move=*/true,
                                         depth + 1);
                    }
                    if (sty.type.has_value() &&
                        (sty.type->kind == TypeKind::Slice || sty.type->kind == TypeKind::MutSlice)) {
                        return {sty.type, true, sty.root_var, {}};
                    }
                    return {std::nullopt, true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                    auto found = lookup_var_scoped(scopes, node.var_name);
                    if (!found.has_value()) {
                        return {};
                    }
                    const size_t sidx = found->first;
                    VarSlot* slot = found->second;
                    if (is_borrow_kind(slot->type.kind)) {
                        diags_.push_back(make_diag(
                            "NestedBorrow",
                            path,
                            "Cannot borrow variable '" + node.var_name +
                                "' which is already a borrow",
                            "owned or copy variable",
                            type_to_string(slot->type)));
                    } else if (!slot->is_copy && !slot->is_global && slot->state != MoveState::Owned) {
                        diags_.push_back(make_diag(
                            "UseAfterMove",
                            path,
                            "Cannot borrow moved affine variable '" + node.var_name + "'",
                            "owned variable",
                            node.var_name));
                    } else {
                        check_not_locked(sidx, node.var_name, path, "borrow");
                    }
                    return {TelosType::make_ref(slot->type), true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                    auto found = lookup_var_scoped(scopes, node.var_name);
                    if (!found.has_value()) {
                        return {};
                    }
                    const size_t sidx = found->first;
                    VarSlot* slot = found->second;
                    if (is_borrow_kind(slot->type.kind)) {
                        diags_.push_back(make_diag(
                            "NestedBorrow",
                            path,
                            "Cannot mutably borrow variable '" + node.var_name +
                                "' which is already a borrow",
                            "owned variable",
                            type_to_string(slot->type)));
                    } else if (slot->is_global) {
                        diags_.push_back(make_diag(
                            "ImmutableGlobal",
                            path,
                            "Cannot mutably borrow module global '" + node.var_name + "'",
                            "local variable",
                            node.var_name));
                    } else if (!slot->is_copy && slot->state != MoveState::Owned) {
                        diags_.push_back(make_diag(
                            "UseAfterMove",
                            path,
                            "Cannot mutably borrow moved affine variable '" + node.var_name + "'",
                            "owned variable",
                            node.var_name));
                    } else {
                        check_not_locked(sidx, node.var_name, path, "mutably borrow");
                        check_not_pinned(scopes, sidx, node.var_name, *slot,
                                         /*allow_sync_interior_mut=*/false, path,
                                         "mutably borrow");
                    }
                    return {TelosType::make_mut_ref(slot->type), true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) return {};
                    const ExprCheckInfo op = check_expr(
                        *node.operand, path + ".operand", scopes, /*allow_move=*/false, depth + 1);
                    if (!op.type.has_value() || !op.type->elem) {
                        return {std::nullopt, true, std::nullopt, {}};
                    }
                    if (op.type->kind == TypeKind::Ref || op.type->kind == TypeKind::MutRef) {
                        if (allow_move && !is_copy(*op.type->elem)) {
                            diags_.push_back(make_diag(
                                "MoveOutOfBorrow",
                                path,
                                "Cannot dereference non-Copy type '" + type_to_string(*op.type->elem) +
                                    "' out of borrow",
                                "Copy target type",
                                type_to_string(*op.type->elem)));
                        }
                        return {*op.type->elem, true, std::nullopt, {}};
                    }
                    if (op.type->kind == TypeKind::Box) {
                        if (allow_move && !is_copy(*op.type->elem)) {
                            if (op.rooted_in_borrow) {
                                diags_.push_back(make_diag(
                                    "MoveOutOfBorrow",
                                    path,
                                    "Cannot move non-Copy value out of borrowed box",
                                    "Copy target type",
                                    type_to_string(*op.type->elem)));
                            } else if (op.root_var.has_value()) {
                                if (auto found = lookup_var_scoped(scopes, *op.root_var)) {
                                    check_not_locked(found->first, *op.root_var, path,
                                                     "move out of");
                                    check_not_pinned(scopes, found->first, *op.root_var, *found->second,
                                                     /*allow_sync_interior_mut=*/false, path, "move out of");
                                    if (!found->second->is_copy) {
                                        found->second->state = MoveState::Moved;
                                    }
                                }
                            }
                        }
                        return {*op.type->elem, op.rooted_in_borrow, op.root_var, {}};
                    }
                    return {std::nullopt, true, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                    return {TelosType{TypeKind::U32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                    return {TelosType{TypeKind::U64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                    return {TelosType{TypeKind::F32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                    return {TelosType{TypeKind::F64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                    if (node.operand) {
                        (void)check_expr(*node.operand, path + ".operand", scopes, allow_move, depth + 1);
                    }
                    return {canonicalize_local_type(node.target_type), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                    if (node.operand) {
                        // Inspecting a handle's address as u64 does not consume the handle.
                        const bool op_move =
                            (node.target_type.kind == TypeKind::U64) ? false : allow_move;
                        (void)check_expr(*node.operand, path + ".operand", scopes, op_move, depth + 1);
                    }
                    return {canonicalize_local_type(node.target_type), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (contains_slice_type(canon_elem)) {
                        diags_.push_back(make_diag(
                            "EscapingBorrow",
                            path + ".elem_type",
                            "box_new cannot store borrowed slice type '" +
                                type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice",
                            type_to_string(node.elem_type)));
                    }
                    if (node.value) {
                        (void)check_expr(*node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {TelosType::make_result(TelosType::make_box(canon_elem),
                                                   TelosType{TypeKind::I32}),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (contains_slice_type(canon_elem)) {
                        diags_.push_back(make_diag(
                            "EscapingBorrow",
                            path + ".elem_type",
                            "buf_alloc cannot store borrowed slice type '" +
                                type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice",
                            type_to_string(node.elem_type)));
                    }
                    if (node.len) {
                        (void)check_expr(*node.len, path + ".len", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {TelosType::make_result(TelosType::make_buf(canon_elem),
                                                   TelosType{TypeKind::I32}),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    return {TelosType::make_stack_buf(canon_elem, node.len), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                    if (node.cap) {
                        (void)check_expr(*node.cap, path + ".cap", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {TelosType::make_result(TelosType{TypeKind::Arena},
                                                   TelosType{TypeKind::I32}),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                    if (node.len) {
                        (void)check_expr(*node.len, path + ".len", scopes, /*allow_move=*/true, depth + 1);
                    }
                    auto found = lookup_var_scoped(scopes, node.var_name);
                    if (found.has_value()) {
                        const size_t sidx = found->first;
                        VarSlot* slot = found->second;
                        if (!slot->is_copy && !slot->is_global && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove",
                                path + ".var_name",
                                "Cannot arena_alloc from moved arena variable '" + node.var_name + "'",
                                "owned arena variable",
                                node.var_name));
                        } else {
                            check_not_locked(sidx, node.var_name, path + ".var_name", "allocate from");
                            check_not_pinned(scopes, sidx, node.var_name, *slot,
                                             /*allow_sync_interior_mut=*/false, path + ".var_name",
                                             "allocate from");
                        }
                    }
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    return {TelosType::make_result(TelosType::make_mut_slice(canon_elem),
                                                   TelosType{TypeKind::I32}),
                            /*rooted_in_borrow=*/true, node.var_name, {}};
                } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                     std::is_same_v<T, Expr::ArenaCap>) {
                    if (node.arena) {
                        (void)check_expr(*node.arena, path + ".arena", scopes, /*allow_move=*/false, depth + 1);
                    }
                    return {TelosType{TypeKind::I64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) {
                        (void)check_expr(*node.buf, path + ".buf", scopes, /*allow_move=*/false, depth + 1);
                    }
                    return {TelosType{TypeKind::I64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::BufAsSlice>) {
                    if (!allow_buf_as_slice) {
                        diags_.push_back(make_diag(
                            "EscapingBorrow",
                            path,
                            "buf_as_slice creates a second-class borrowed slice and may only appear "
                            "directly as an argument to call, spawn, slice_len, slice_index, "
                            "subslice, or slice_copy",
                            "direct call, spawn, slice_len, slice_index, subslice, or slice_copy operand",
                            "buf_as_slice(" + node.var_name + ")"));
                    }
                    auto found = lookup_var_scoped(scopes, node.var_name);
                    if (!found.has_value()) return {};
                    const size_t sidx = found->first;
                    VarSlot* slot = found->second;
                    if (!slot->is_copy && !slot->is_global && slot->state != MoveState::Owned) {
                        diags_.push_back(make_diag(
                            "UseAfterMove",
                            path,
                            "Cannot borrow slice from moved buf variable '" + node.var_name + "'",
                            "owned buf variable",
                            node.var_name));
                    } else {
                        check_not_locked(sidx, node.var_name, path, "borrow slice of");
                    }
                    const TelosType* u = &slot->type;
                    if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef ||
                         u->kind == TypeKind::Own) && u->elem) {
                        u = u->elem.get();
                    }
                    if ((u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf) && u->elem) {
                        return {TelosType::make_slice(*u->elem), true, node.var_name, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::BufAsMutSlice>) {
                    auto found = lookup_var_scoped(scopes, node.var_name);
                    if (!found.has_value()) return {};
                    const size_t sidx = found->first;
                    VarSlot* slot = found->second;
                    if (!slot->is_copy && !slot->is_global && slot->state != MoveState::Owned) {
                        diags_.push_back(make_diag(
                            "UseAfterMove",
                            path,
                            "Cannot mutably borrow slice from moved buf variable '" + node.var_name + "'",
                            "owned buf variable",
                            node.var_name));
                    } else {
                        check_not_locked(sidx, node.var_name, path, "mutably borrow slice of");
                        check_not_pinned(scopes, sidx, node.var_name, *slot,
                                         /*allow_sync_interior_mut=*/false, path,
                                         "mutably borrow slice of");
                    }
                    const TelosType* u = &slot->type;
                    if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) {
                        u = u->elem.get();
                    }
                    if ((u->kind == TypeKind::Buf || u->kind == TypeKind::StackBuf) && u->elem) {
                        return {TelosType::make_mut_slice(*u->elem), true, node.var_name, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (contains_slice_type(canon_elem)) {
                        diags_.push_back(make_diag(
                            "EscapingBorrow",
                            path + ".elem_type",
                            "mutex_new cannot store borrowed slice type '" +
                                type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice",
                            type_to_string(node.elem_type)));
                    }
                    if (node.init) {
                        (void)check_expr(*node.init, path + ".init", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {TelosType::make_mutex(canon_elem), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (node.init) {
                        (void)check_expr(*node.init, path + ".init", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {TelosType::make_atomic(canon_elem), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    ExprCheckInfo tgt;
                    if (node.target) {
                        tgt = check_expr(*node.target, path + ".target", scopes,
                                         /*allow_move=*/false, depth + 1);
                    }
                    if (tgt.type.has_value()) {
                        const TelosType* u = &(*tgt.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::Atomic && u->elem) {
                            return {*u->elem, false, std::nullopt, {}};
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    ExprCheckInfo tgt;
                    if (node.target) {
                        tgt = check_expr(*node.target, path + ".target", scopes,
                                         /*allow_move=*/false, depth + 1);
                    }
                    if (node.delta) {
                        (void)check_expr(*node.delta, path + ".delta", scopes,
                                         /*allow_move=*/true, depth + 1);
                    }
                    if (tgt.type.has_value()) {
                        const TelosType* u = &(*tgt.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::Atomic && u->elem) {
                            return {*u->elem, false, std::nullopt, {}};
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (node.target) {
                        (void)check_expr(*node.target, path + ".target", scopes,
                                         /*allow_move=*/false, depth + 1);
                    }
                    if (node.expected) {
                        (void)check_expr(*node.expected, path + ".expected", scopes,
                                         /*allow_move=*/true, depth + 1);
                    }
                    if (node.desired) {
                        (void)check_expr(*node.desired, path + ".desired", scopes,
                                         /*allow_move=*/true, depth + 1);
                    }
                    return {TelosType{TypeKind::Bool}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    if (!allow_spawn_binding) {
                        diags_.push_back(make_diag(
                            "UnjoinedThread",
                            path,
                            "spawn expression must be directly bound to a local thread_handle variable "
                            "(let t: thread_handle<R> = spawn(...); join(t))",
                            "direct let or assignment binding to thread_handle",
                            "unbound spawn(" + node.callee_id + ")"));
                    }
                    // Aliasing exclusivity across spawn args
                    std::map<std::string, CallArgUseCounts> use_counts;
                    for (const auto& arg : node.args) {
                        collect_call_arg_uses(arg, scopes, /*allow_move=*/true, use_counts, depth + 1);
                    }
                    for (const auto& [vname, c] : use_counts) {
                        const VarSlot* slot = lookup_var_const(scopes, vname);
                        const bool is_affine = (slot != nullptr && !slot->is_copy);
                        const bool mut_conflict =
                            c.mut_borrows > 1 ||
                            (c.mut_borrows >= 1 && (c.shared_borrows >= 1 || c.direct_uses >= 1));
                        const bool shared_move_conflict =
                            is_affine && c.shared_borrows >= 1 && c.moving_uses >= 1;
                        if (mut_conflict || shared_move_conflict) {
                            diags_.push_back(make_diag(
                                "BorrowConflict",
                                path,
                                "Aliasing conflict on variable '" + vname + "' in spawn of '" +
                                    node.callee_id + "'",
                                "non-conflicting borrows/moves",
                                vname));
                        }
                    }

                    std::set<VarKey> pins;
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        collect_spawn_borrowed_vars(node.args[i], scopes, pins, depth + 1);
                        (void)check_expr(node.args[i], path + ".args[" + std::to_string(i) + "]",
                                         scopes, /*allow_move=*/true, depth + 1,
                                         /*allow_buf_as_slice=*/true);
                    }

                    const auto it = callee_ret_types_.find(node.callee_id);
                    if (it != callee_ret_types_.end()) {
                        return {TelosType::make_thread_handle(it->second), false, std::nullopt,
                                std::move(pins)};
                    }
                    return {std::nullopt, false, std::nullopt, std::move(pins)};
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    VarSlot* slot = lookup_var(scopes, node.handle_var);
                    if (slot == nullptr) {
                        return {};
                    }
                    if (slot->state != MoveState::Owned) {
                        diags_.push_back(make_diag(
                            "UseAfterMove",
                            path,
                            "Thread handle '" + node.handle_var + "' has already been joined",
                            "live unjoined thread_handle",
                            node.handle_var));
                    } else {
                        slot->state = MoveState::Moved;
                        slot->pinned_vars.clear();
                    }
                    if (slot->type.kind == TypeKind::ThreadHandle && slot->type.elem) {
                        return {*slot->type.elem, false, std::nullopt, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                    return {std::nullopt, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                    return {canonicalize_local_type(node.fn_ptr_type), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                    if (node.operand) {
                        (void)check_expr(*node.operand, path + ".operand", scopes, /*allow_move=*/false, depth + 1);
                    }
                    return {TelosType{TypeKind::Bool}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                    ExprCheckInfo cinfo;
                    if (node.callee) {
                        cinfo = check_expr(*node.callee, path + ".callee", scopes, /*allow_move=*/false, depth + 1);
                    }
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        (void)check_expr(node.args[i], path + ".args[" + std::to_string(i) + "]",
                                         scopes, /*allow_move=*/true, depth + 1, /*allow_buf_as_slice=*/true);
                    }
                    if (cinfo.type.has_value() && cinfo.type->kind == TypeKind::FnPtr && cinfo.type->elem) {
                        return {*cinfo.type->elem, false, std::nullopt, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                    return {TelosType::make_condvar(), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                    if (node.condvar) (void)check_expr(*node.condvar, path + ".condvar", scopes, false, depth + 1);
                    if (node.mutex) (void)check_expr(*node.mutex, path + ".mutex", scopes, false, depth + 1);
                    if (node.timeout_ns) (void)check_expr(*node.timeout_ns, path + ".timeout_ns", scopes, true, depth + 1);
                    return {TelosType{TypeKind::Bool}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (contains_slice_type(canon_elem)) {
                        diags_.push_back(make_diag(
                            "EscapingBorrow", path + ".elem_type",
                            "rwlock_new cannot store borrowed slice type '" + type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice", type_to_string(node.elem_type)));
                    }
                    if (node.init) {
                        (void)check_expr(*node.init, path + ".init", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {TelosType::make_rwlock(canon_elem), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (contains_slice_type(canon_elem)) {
                        diags_.push_back(make_diag(
                            "EscapingBorrow", path + ".elem_type",
                            "arc_new cannot store borrowed slice type '" + type_to_string(node.elem_type) + "'",
                            "owned or copy element type without slice", type_to_string(node.elem_type)));
                    }
                    if (node.value) {
                        (void)check_expr(*node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    }
                    return {TelosType::make_arc(canon_elem), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                    ExprCheckInfo ainfo;
                    if (node.arc) {
                        ainfo = check_expr(*node.arc, path + ".arc", scopes, /*allow_move=*/false, depth + 1);
                    }
                    if (ainfo.type.has_value()) {
                        const TelosType* u = &(*ainfo.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::Arc && u->elem) {
                            return {TelosType::make_arc(*u->elem), false, std::nullopt, {}};
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                    ExprCheckInfo ainfo;
                    std::optional<VarKey> root_key;
                    if (node.arc) {
                        root_key = resolve_root_var_key(*node.arc, scopes);
                        ainfo = check_expr(*node.arc, path + ".arc", scopes, /*allow_move=*/false, depth + 1);
                    }
                    std::set<VarKey> pins = ainfo.spawn_pins;
                    if (root_key.has_value()) {
                        pins.insert(*root_key);
                    }
                    if (ainfo.type.has_value()) {
                        const TelosType* u = &(*ainfo.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::Arc && u->elem) {
                            return {TelosType::make_ref(*u->elem), /*rooted_in_borrow=*/true,
                                    root_key.has_value() ? std::optional<std::string>(root_key->second)
                                                         : ainfo.root_var,
                                    std::move(pins)};
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                    if (node.arc) {
                        (void)check_expr(*node.arc, path + ".arc", scopes, /*allow_move=*/false, depth + 1);
                    }
                    return {TelosType{TypeKind::I64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs> ||
                                     std::is_same_v<T, Expr::ClockRealtimeNs>) {
                    return {TelosType{TypeKind::I64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    return {TelosType::make_vec(canon_elem), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap>) {
                    if (node.vec) (void)check_expr(*node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    return {TelosType{TypeKind::I64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                    if (node.vec) (void)check_expr(*node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    if (node.value) (void)check_expr(*node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    return {TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VecPop>) {
                    ExprCheckInfo vi;
                    if (node.vec) vi = check_expr(*node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    if (vi.type.has_value()) {
                        const TelosType* u = &(*vi.type);
                        if ((u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                        if (u->kind == TypeKind::Vec && u->elem) {
                            return {TelosType::make_result(*u->elem, TelosType{TypeKind::I32}), false, std::nullopt, {}};
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                     std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                    ExprCheckInfo vi;
                    std::optional<VarKey> root_key;
                    if (node.vec) {
                        root_key = resolve_root_var_key(*node.vec, scopes);
                        vi = check_expr(*node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    }
                    if (node.index) (void)check_expr(*node.index, path + ".index", scopes, /*allow_move=*/false, depth + 1);
                    if (vi.type.has_value()) {
                        const TelosType* u = &(*vi.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::Vec && u->elem) {
                            if constexpr (std::is_same_v<T, Expr::VecGet>) {
                                return {*u->elem, false, std::nullopt, {}};
                            } else if constexpr (std::is_same_v<T, Expr::VecBorrow>) {
                                std::set<VarKey> pins = vi.spawn_pins;
                                if (root_key.has_value()) pins.insert(*root_key);
                                return {TelosType::make_ref(*u->elem), true,
                                        root_key.has_value() ? std::optional<std::string>(root_key->second) : vi.root_var,
                                        std::move(pins)};
                            } else if constexpr (std::is_same_v<T, Expr::VecBorrowMut>) {
                                std::set<VarKey> pins = vi.spawn_pins;
                                if (root_key.has_value()) pins.insert(*root_key);
                                return {TelosType::make_mut_ref(*u->elem), true,
                                        root_key.has_value() ? std::optional<std::string>(root_key->second) : vi.root_var,
                                        std::move(pins)};
                            } else {
                                return {TelosType::make_result(*u->elem, TelosType{TypeKind::I32}), false, std::nullopt, {}};
                            }
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::VecAsSlice> || std::is_same_v<T, Expr::VecAsMutSlice>) {
                    ExprCheckInfo vi;
                    std::optional<VarKey> root_key;
                    if (node.vec) {
                        root_key = resolve_root_var_key(*node.vec, scopes);
                        vi = check_expr(*node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    }
                    if (vi.type.has_value()) {
                        const TelosType* u = &(*vi.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::MutRef || u->kind == TypeKind::Own) && u->elem) {
                            u = u->elem.get();
                        }
                        if (u->kind == TypeKind::Vec && u->elem) {
                            std::set<VarKey> pins = vi.spawn_pins;
                            if (root_key.has_value()) pins.insert(*root_key);
                            TelosType st = std::is_same_v<T, Expr::VecAsMutSlice>
                                               ? TelosType::make_mut_slice(*u->elem)
                                               : TelosType::make_slice(*u->elem);
                            return {std::move(st), true,
                                    root_key.has_value() ? std::optional<std::string>(root_key->second) : vi.root_var,
                                    std::move(pins)};
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (node.value) (void)check_expr(*node.value, path + ".value", scopes, /*allow_move=*/true, depth + 1);
                    if (node.drop_fn) (void)check_expr(*node.drop_fn, path + ".drop_fn", scopes, /*allow_move=*/false, depth + 1);
                    return {TelosType::make_result(TelosType::make_arc(canon_elem), TelosType{TypeKind::I32}), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                    if (node.arc) (void)check_expr(*node.arc, path + ".arc", scopes, /*allow_move=*/true, depth + 1);
                    return {TelosType::make_handle(node.tag), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcCloneRaw>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (node.raw) (void)check_expr(*node.raw, path + ".raw", scopes, /*allow_move=*/false, depth + 1);
                    return {TelosType::make_arc(canon_elem), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                    const TelosType canon_elem = canonicalize_local_type(node.elem_type);
                    if (node.raw) (void)check_expr(*node.raw, path + ".raw", scopes, /*allow_move=*/false, depth + 1);
                    return {TelosType::make_ref(canon_elem), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                    ExprCheckInfo ti;
                    if (node.target) ti = check_expr(*node.target, path + ".target", scopes, /*allow_move=*/false, depth + 1);
                    if (node.delta) (void)check_expr(*node.delta, path + ".delta", scopes, /*allow_move=*/false, depth + 1);
                    if (ti.type.has_value()) {
                        const TelosType* u = &(*ti.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                        if (u->kind == TypeKind::Atomic && u->elem) return {*u->elem, false, std::nullopt, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                    ExprCheckInfo ti;
                    if (node.target) ti = check_expr(*node.target, path + ".target", scopes, /*allow_move=*/false, depth + 1);
                    if (node.value) (void)check_expr(*node.value, path + ".value", scopes, /*allow_move=*/false, depth + 1);
                    if (ti.type.has_value()) {
                        const TelosType* u = &(*ti.type);
                        if ((u->kind == TypeKind::Ref || u->kind == TypeKind::Own) && u->elem) u = u->elem.get();
                        if (u->kind == TypeKind::Atomic && u->elem) return {*u->elem, false, std::nullopt, {}};
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::HandleNull>) {
                    return {TelosType::make_handle(node.tag), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                    if (node.operand) (void)check_expr(*node.operand, path + ".operand", scopes, /*allow_move=*/false, depth + 1);
                    return {TelosType{TypeKind::Bool}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                    if (node.ptr) (void)check_expr(*node.ptr, path + ".ptr", scopes, /*allow_move=*/false, depth + 1);
                    if (node.len) (void)check_expr(*node.len, path + ".len", scopes, /*allow_move=*/false, depth + 1);
                    TelosType st = std::is_same_v<T, Expr::RawPtrAsMutSlice>
                                       ? TelosType::make_mut_slice(TelosType{TypeKind::U8})
                                       : TelosType::make_slice(TelosType{TypeKind::U8});
                    return {std::move(st), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                    if (node.slice) (void)check_expr(*node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    return {TelosType::make_handle("RawBuf"), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                    return {TelosType{TypeKind::I32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                    return {TelosType{TypeKind::U32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                    if (node.align) (void)check_expr(*node.align, path + ".align", scopes, /*allow_move=*/false, depth + 1);
                    if (node.size) (void)check_expr(*node.size, path + ".size", scopes, /*allow_move=*/false, depth + 1);
                    return {TelosType::make_handle("RawBuf"), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                    if (node.operand) (void)check_expr(*node.operand, path + ".operand", scopes, /*allow_move=*/false, depth + 1);
                    return {TelosType::make_slice(TelosType{TypeKind::U8}), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                    if (node.a) (void)check_expr(*node.a, path + ".a", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    if (node.b) (void)check_expr(*node.b, path + ".b", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    return {TelosType{std::is_same_v<T, Expr::SliceCmp> ? TypeKind::I32 : TypeKind::Bool},
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                    if (node.slice) (void)check_expr(*node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    if (node.needle) (void)check_expr(*node.needle, path + ".needle", scopes, /*allow_move=*/true, depth + 1);
                    return {TelosType{TypeKind::I64}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                    if (node.vec) (void)check_expr(*node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    if (node.additional) (void)check_expr(*node.additional, path + ".additional", scopes, /*allow_move=*/true, depth + 1);
                    return {TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                    if (node.vec) (void)check_expr(*node.vec, path + ".vec", scopes, /*allow_move=*/false, depth + 1);
                    if (node.src) (void)check_expr(*node.src, path + ".src", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    return {TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32}),
                            false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                    if (node.slice) (void)check_expr(*node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    if (node.offset) (void)check_expr(*node.offset, path + ".offset", scopes, /*allow_move=*/true, depth + 1);
                    return {node.target_type, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                    if (node.slice) (void)check_expr(*node.slice, path + ".slice", scopes, /*allow_move=*/false, depth + 1, /*allow_buf_as_slice=*/true);
                    if (node.offset) (void)check_expr(*node.offset, path + ".offset", scopes, /*allow_move=*/true, depth + 1);
                    return {TelosType{TypeKind::U32}, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                    auto found = lookup_var_scoped(scopes, node.var_name);
                    if (found.has_value()) {
                        const size_t sidx = found->first;
                        VarSlot* slot = found->second;
                        if (slot->is_global) {
                            diags_.push_back(make_diag(
                                "ImmutableGlobal", path,
                                "Cannot take mutable address of module global '" + node.var_name + "'",
                                "local variable", node.var_name));
                        } else if (!slot->is_copy && slot->state != MoveState::Owned) {
                            diags_.push_back(make_diag(
                                "UseAfterMove", path,
                                "Cannot take mutable address of moved variable '" + node.var_name + "'",
                                "owned variable", node.var_name));
                        } else {
                            check_not_locked(sidx, node.var_name, path, "take mutable address of");
                            check_not_pinned(scopes, sidx, node.var_name, *slot,
                                             /*allow_sync_interior_mut=*/false, path,
                                             "take mutable address of");
                        }
                    }
                    return {TelosType::make_handle("RawBuf"), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                    if (node.ptr) (void)check_expr(*node.ptr, path + ".ptr", scopes, /*allow_move=*/false, depth + 1);
                    if (node.byte_offset) (void)check_expr(*node.byte_offset, path + ".byte_offset", scopes, /*allow_move=*/true, depth + 1);
                    return {TelosType::make_handle("RawBuf"), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                    if (node.ptr) (void)check_expr(*node.ptr, path + ".ptr", scopes, /*allow_move=*/false, depth + 1);
                    return {TelosType::make_handle("RawBuf"), false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                    if (node.ptr) (void)check_expr(*node.ptr, path + ".ptr", scopes, /*allow_move=*/false, depth + 1);
                    return {node.value_type, false, std::nullopt, {}};
                } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                    return {TelosType{TypeKind::U64}, false, std::nullopt, {}};
                }
            },
            expr.node);
    }

    const TelosModule& mod_;
    const ImportedSymbolTable* imports_ = nullptr;
    BorrowTypeTables types_;
    std::unordered_map<std::string, TelosType> callee_ret_types_;
    std::unordered_set<std::string> extern_callee_ids_;
    std::unordered_map<std::string, std::string> global_canonical_key_;
    std::set<VarKey> active_locked_vars_;
    std::vector<RepairDiagnostic> diags_;
};

}  // namespace

bool is_copy_type(const TelosType& t,
                  const TelosModule& mod,
                  const ImportedSymbolTable* imports) {
    const BorrowTypeTables tables = build_borrow_type_tables(mod, imports);
    const TelosType canon_t =
        canonicalize_type_with_maps(t, tables.direct_structs, tables.direct_enums);
    return is_copy_type_impl(canon_t, tables.canonical_structs, tables.canonical_enums);
}

bool is_linear_type(const TelosType& t,
                    const TelosModule& mod,
                    const ImportedSymbolTable* imports) {
    const BorrowTypeTables tables = build_borrow_type_tables(mod, imports);
    const TelosType canon_t =
        canonicalize_type_with_maps(t, tables.direct_structs, tables.direct_enums);
    return canon_t.kind == TypeKind::ThreadHandle ||
           is_linear_resource_type_impl(canon_t, tables.canonical_structs, tables.canonical_enums);
}

BorrowCheckResult TelosBorrowChecker::check(const TelosModule& mod,
                                            const ImportedSymbolTable* imports) const {
    BorrowCheckerImpl impl(mod, imports);
    return impl.run();
}

}  // namespace telos
