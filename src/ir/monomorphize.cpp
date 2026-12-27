#include "telos/monomorphize.hpp"

#include "telos/codec.hpp"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace telos {

namespace {

using dendron::ErrorCode;
using dendron::synth::RepairDiagnostic;
using dendron::synth::SynthStage;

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

bool is_reserved_primitive_name(std::string_view s) noexcept {
    return s == "void" || s == "bool" || s == "i32" || s == "i64" ||
           s == "u8" || s == "u32" || s == "u64" || s == "f32" ||
           s == "f64" || s == "str_z";
}

// Injective, reversible identifier sanitizer:
//   [A-Za-z0-9] -> itself, '_' -> "__", any other byte -> "_xHH" (lowercase hex).
// After a '_' the next byte is either '_' (literal underscore) or 'x' (escape), so decoding is
// unambiguous and distinct inputs (e.g. "a.b" vs "a_x2e_b") can never collide.
std::string sanitize_ident_segment(std::string_view sv) {
    std::string out;
    out.reserve(sv.size());
    for (unsigned char c : sv) {
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) {
            out.push_back(static_cast<char>(c));
        } else if (c == '_') {
            out.append("__");
        } else {
            char hex[8];
            std::snprintf(hex, sizeof(hex), "_x%02x", static_cast<unsigned>(c));
            out.append(hex);
        }
    }
    return out;
}

// Length-prefixed sanitized segment: "<len>_<sanitized>".
void append_segment(std::string& out, std::string_view raw) {
    const std::string s = sanitize_ident_segment(raw);
    out.append(std::to_string(s.size()));
    out.push_back('_');
    out.append(s);
}

bool has_reserved_prefix(std::string_view s) noexcept {
    if (s.starts_with("fn:")) {
        s.remove_prefix(3);
    }
    return s.starts_with(kMonomorphReservedPrefix);
}

// Maximum nesting depth of a type (leaf = 0). Saturates just above kMaxTypeDepth.
uint32_t type_depth_of(const TelosType& t, uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return depth;
    }
    uint32_t best = depth;
    if (t.elem) best = std::max(best, type_depth_of(*t.elem, depth + 1));
    if (t.err_type) best = std::max(best, type_depth_of(*t.err_type, depth + 1));
    for (const auto& ta : t.type_args) {
        best = std::max(best, type_depth_of(ta, depth + 1));
        if (best > kMaxTypeDepth) break;
    }
    return best;
}

// Node count of a type, saturating at `cap + 1`.
size_t count_type_nodes(const TelosType& t, size_t cap, uint32_t depth = 0) {
    if (depth > kMaxTypeDepth + 1) {
        return cap + 1;
    }
    size_t n = 1;
    if (t.elem) n += count_type_nodes(*t.elem, cap, depth + 1);
    if (n > cap) return cap + 1;
    if (t.err_type) n += count_type_nodes(*t.err_type, cap, depth + 1);
    if (n > cap) return cap + 1;
    for (const auto& ta : t.type_args) {
        n += count_type_nodes(ta, cap, depth + 1);
        if (n > cap) return cap + 1;
    }
    return n;
}

RepairDiagnostic make_diag(ErrorCode err_code,
                           std::string code,
                           std::string path,
                           std::string message,
                           std::string expected = {},
                           std::string actual = {}) {
    RepairDiagnostic d;
    d.stage = SynthStage::Validate;
    d.error_code = err_code;
    d.code = std::move(code);
    d.json_path = std::move(path);
    d.message = std::move(message);
    d.expected = std::move(expected);
    d.actual = std::move(actual);
    return d;
}

enum class MangleStatus : uint8_t { Ok, DepthExceeded, LengthExceeded };

const char* primitive_mangle_code(TypeKind k) noexcept {
    switch (k) {
        case TypeKind::Void: return "void";
        case TypeKind::Bool: return "bool";
        case TypeKind::I32:  return "i32";
        case TypeKind::I64:  return "i64";
        case TypeKind::U8:   return "u8";
        case TypeKind::U32:  return "u32";
        case TypeKind::U64:  return "u64";
        case TypeKind::F32:  return "f32";
        case TypeKind::F64:  return "f64";
        case TypeKind::StrZ: return "strz";
        default:             return nullptr;
    }
}

const char* wrapper_mangle_code(TypeKind k) noexcept {
    switch (k) {
        case TypeKind::Slice:        return "Sl_";
        case TypeKind::MutSlice:     return "MSl_";
        case TypeKind::Box:          return "Box_";
        case TypeKind::Buf:          return "Buf_";
        case TypeKind::Mutex:        return "Mtx_";
        case TypeKind::Atomic:       return "Atm_";
        case TypeKind::ThreadHandle: return "Thr_";
        case TypeKind::RwLock:       return "Rwl_";
        case TypeKind::Arc:          return "Arc_";
        case TypeKind::Vec:          return "Vec_";
        case TypeKind::Own:          return "Own_";
        case TypeKind::Ref:          return "Ref_";
        case TypeKind::MutRef:       return "MRef_";
        default:                     return nullptr;
    }
}

bool imports_have_generics(const ImportedSymbolTable* imports) noexcept {
    if (imports == nullptr) {
        return false;
    }
    if (!imports->canonical_generic_structs.empty() || !imports->canonical_generic_funcs.empty()) {
        return true;
    }
    for (const auto& [_, view] : imports->modules_by_alias) {
        if (!view.generic_structs.empty() || !view.generic_funcs.empty()) {
            return true;
        }
    }
    return false;
}

struct TemplateContext {
    bool is_local = true;
    std::string owner_module;
    std::string template_desc;  // e.g. "lib::fn:f" (diagnostics only)
    const std::unordered_map<std::string, std::string>* owner_import_aliases = nullptr;
};

struct ResolvedGenericStruct {
    bool is_local = true;
    bool foreign_private = false;  // private template of a module other than the referencing owner
    std::string owner_module;
    const StructDecl* decl = nullptr;
    const std::unordered_map<std::string, std::string>* owner_import_aliases = nullptr;
};

struct ResolvedGenericFunc {
    bool is_local = true;
    bool foreign_private = false;
    std::string owner_module;
    const FuncDecl* decl = nullptr;
    const std::unordered_map<std::string, std::string>* owner_import_aliases = nullptr;
};

enum class OwnerSymKind : uint8_t { Type, Func, Global };

// RAII lexical scope for local-binder tracking inside imported generic templates.
class LocalScopeGuard {
public:
    LocalScopeGuard(std::vector<std::unordered_set<std::string>>& scopes, bool active)
        : scopes_(scopes), active_(active) {
        if (active_) {
            scopes_.emplace_back();
        }
    }
    ~LocalScopeGuard() {
        if (active_ && !scopes_.empty()) {
            scopes_.pop_back();
        }
    }
    LocalScopeGuard(const LocalScopeGuard&) = delete;
    LocalScopeGuard& operator=(const LocalScopeGuard&) = delete;

    void bind(const std::string& name) {
        if (active_ && !scopes_.empty()) {
            scopes_.back().insert(name);
        }
    }

private:
    std::vector<std::unordered_set<std::string>>& scopes_;
    bool active_;
};

class MonomorphizerImpl {
public:
    MonomorphizerImpl(const TelosModule& mod, const ImportedSymbolTable* imports)
        : mod_(mod), imports_(imports) {
        root_ctx_.is_local = true;
        root_ctx_.owner_module = mod.module_name;
        root_ctx_.template_desc = mod.module_name;

        for (const auto& s : mod_.structs) {
            if (!s.type_params.empty()) {
                local_generic_structs_.emplace(s.name, &s);
            } else {
                existing_struct_names_.insert(s.name);
            }
        }
        for (const auto& e : mod_.enums) {
            existing_enum_names_.insert(e.name);
        }
        for (const auto& g : mod_.globals) {
            existing_global_ids_.insert(g.id);
            existing_global_names_.insert(g.name);
        }
        for (const auto& ext : mod_.externs) {
            existing_extern_ids_.insert(ext.id);
        }
        for (const auto& fn : mod_.functions) {
            if (!fn.type_params.empty()) {
                local_generic_funcs_.emplace(fn.id, &fn);
            } else {
                existing_fn_ids_.insert(fn.id);
                existing_fn_names_.insert(fn.name);
            }
        }
        if (imports_ != nullptr) {
            for (const auto& [alias, view] : imports_->modules_by_alias) {
                // Deterministic choice if one module is imported under several aliases.
                auto [it, inserted] = module_to_root_alias_.emplace(view.module_name, alias);
                if (!inserted && alias < it->second) {
                    it->second = alias;
                }
            }
        }
    }

    MonomorphizeOutcome run() {
        MonomorphizeOutcome out;

        if (uses_v6_features(mod_) && mod_.ir_version < 6) {
            diags_.push_back(make_diag(
                ErrorCode::EnumConstraintViolation,
                "InvalidIrVersion",
                "$.ir_version",
                "Generic IR features require ir_version >= 6 (found ir_version " +
                    std::to_string(mod_.ir_version) + ")",
                "6",
                std::to_string(mod_.ir_version)));
            out.ok = false;
            out.diagnostics = std::move(diags_);
            return out;
        }

        // Phase 1: Strict fail-closed validation of all local declarations (including uninstantiated templates)
        validate_all_decls();
        if (!diags_.empty()) {
            out.ok = false;
            out.diagnostics = std::move(diags_);
            return out;
        }

        // Phase 2: Specialize concrete module declarations & demand-driven instantiation
        TelosModule concrete;
        concrete.ir_version = mod_.ir_version;
        concrete.module_name = mod_.module_name;
        concrete.imports = mod_.imports;

        const SubstMap empty_subst;

        // Concrete structs
        for (size_t i = 0; i < mod_.structs.size(); ++i) {
            const auto& s = mod_.structs[i];
            if (!s.type_params.empty()) {
                continue;  // Remove generic template from concrete output
            }
            StructDecl cs = s;
            const std::string spath = "$.structs[" + std::to_string(i) + "]";
            for (size_t j = 0; j < cs.fields.size(); ++j) {
                cs.fields[j].type = substitute_type(
                    cs.fields[j].type, empty_subst, root_ctx_,
                    spath + ".fields[" + std::to_string(j) + "].type", 0, 0);
            }
            for (size_t j = 0; j < cs.invariants.size(); ++j) {
                cs.invariants[j] = substitute_expr(
                    cs.invariants[j], empty_subst, root_ctx_,
                    spath + ".invariants[" + std::to_string(j) + "]", 0, 0);
            }
            concrete.structs.push_back(std::move(cs));
        }

        // Concrete enums
        for (size_t i = 0; i < mod_.enums.size(); ++i) {
            EnumDecl ce = mod_.enums[i];
            const std::string epath = "$.enums[" + std::to_string(i) + "]";
            for (size_t j = 0; j < ce.variants.size(); ++j) {
                if (ce.variants[j].payload.has_value()) {
                    ce.variants[j].payload = substitute_type(
                        *ce.variants[j].payload, empty_subst, root_ctx_,
                        epath + ".variants[" + std::to_string(j) + "].payload", 0, 0);
                }
            }
            concrete.enums.push_back(std::move(ce));
        }

        // Concrete globals
        for (size_t i = 0; i < mod_.globals.size(); ++i) {
            GlobalDecl cg = mod_.globals[i];
            const std::string gpath = "$.globals[" + std::to_string(i) + "]";
            cg.type = substitute_type(cg.type, empty_subst, root_ctx_, gpath + ".type", 0, 0);
            cg.init = substitute_expr(cg.init, empty_subst, root_ctx_, gpath + ".init", 0, 0);
            concrete.globals.push_back(std::move(cg));
        }

        // Concrete externs
        for (size_t i = 0; i < mod_.externs.size(); ++i) {
            ExternFuncDecl ce = mod_.externs[i];
            const std::string epath = "$.externs[" + std::to_string(i) + "]";
            for (size_t j = 0; j < ce.params.size(); ++j) {
                ce.params[j].type = substitute_type(
                    ce.params[j].type, empty_subst, root_ctx_,
                    epath + ".params[" + std::to_string(j) + "].type", 0, 0);
            }
            ce.ret_type = substitute_type(ce.ret_type, empty_subst, root_ctx_, epath + ".ret_type", 0, 0);
            for (size_t j = 0; j < ce.requires_exprs.size(); ++j) {
                ce.requires_exprs[j] = substitute_expr(
                    ce.requires_exprs[j], empty_subst, root_ctx_,
                    epath + ".requires[" + std::to_string(j) + "]", 0, 0);
            }
            for (size_t j = 0; j < ce.ensures_exprs.size(); ++j) {
                ce.ensures_exprs[j] = substitute_expr(
                    ce.ensures_exprs[j], empty_subst, root_ctx_,
                    epath + ".ensures[" + std::to_string(j) + "]", 0, 0);
            }
            concrete.externs.push_back(std::move(ce));
        }

        // Concrete functions
        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            const auto& fn = mod_.functions[i];
            if (!fn.type_params.empty()) {
                continue;  // Remove generic template from concrete output
            }
            FuncDecl cf = fn;
            const std::string fpath = "$.functions[" + std::to_string(i) + "]";
            for (size_t j = 0; j < cf.params.size(); ++j) {
                cf.params[j].type = substitute_type(
                    cf.params[j].type, empty_subst, root_ctx_,
                    fpath + ".params[" + std::to_string(j) + "].type", 0, 0);
            }
            cf.ret_type = substitute_type(cf.ret_type, empty_subst, root_ctx_, fpath + ".ret_type", 0, 0);
            for (size_t j = 0; j < cf.requires_exprs.size(); ++j) {
                cf.requires_exprs[j] = substitute_expr(
                    cf.requires_exprs[j], empty_subst, root_ctx_,
                    fpath + ".requires[" + std::to_string(j) + "]", 0, 0);
            }
            for (size_t j = 0; j < cf.ensures_exprs.size(); ++j) {
                cf.ensures_exprs[j] = substitute_expr(
                    cf.ensures_exprs[j], empty_subst, root_ctx_,
                    fpath + ".ensures[" + std::to_string(j) + "]", 0, 0);
            }
            cf.body = substitute_stmts(cf.body, empty_subst, root_ctx_, fpath + ".body", 0, 0);
            concrete.functions.push_back(std::move(cf));
        }

        // Concrete tests
        for (size_t i = 0; i < mod_.tests.size(); ++i) {
            TestDecl ct = mod_.tests[i];
            const std::string tpath = "$.tests[" + std::to_string(i) + "]";
            for (size_t j = 0; j < ct.args.size(); ++j) {
                ct.args[j] = substitute_expr(
                    ct.args[j], empty_subst, root_ctx_,
                    tpath + ".args[" + std::to_string(j) + "]", 0, 0);
            }
            if (ct.expected_ret.has_value()) {
                ct.expected_ret = substitute_expr(
                    *ct.expected_ret, empty_subst, root_ctx_, tpath + ".expected_ret", 0, 0);
            }
            concrete.tests.push_back(std::move(ct));
        }

        if (!diags_.empty()) {
            out.ok = false;
            out.diagnostics = std::move(diags_);
            return out;
        }

        // Append deterministically generated monomorphized structs & functions
        for (auto& ms : generated_structs_) {
            concrete.structs.push_back(std::move(ms));
        }
        for (auto& mf : generated_funcs_) {
            concrete.functions.push_back(std::move(mf));
        }

        out.ok = true;
        out.module = std::move(concrete);
        return out;
    }

private:
    using SubstMap = std::unordered_map<std::string, TelosType>;

    std::string find_root_alias_for_module(std::string_view module_name) const {
        if (const auto it = module_to_root_alias_.find(std::string(module_name));
            it != module_to_root_alias_.end()) {
            return it->second;
        }
        return {};
    }

    // Resolve a generic struct/function template reference in `ctx`:
    //  - root module (ctx.is_local): bare -> local template, `alias::x` -> PUBLIC template of the
    //    module imported under `alias` (via modules_by_alias).
    //  - imported template (owner module O): bare -> template of O (public or private),
    //    `a::x` -> template of the module O imports as `a`; private templates of a module other
    //    than O are flagged `foreign_private` (callers fail closed).
    template <typename Resolved, typename Imported>
    std::optional<Resolved> resolve_generic_impl(
        std::string_view name,
        const TemplateContext& ctx,
        const std::unordered_map<std::string, Imported>& canonical,
        const Imported* (ImportedModuleView::*view_find)(std::string_view) const noexcept,
        const std::unordered_map<std::string, const std::remove_cvref_t<decltype(std::declval<Imported>().decl)>*>& locals) const {
        const auto make = [&](const Imported& g, bool foreign_private) {
            Resolved r;
            r.is_local = false;
            r.foreign_private = foreign_private;
            r.owner_module = g.owner_module;
            r.decl = &g.decl;
            r.owner_import_aliases = &g.import_aliases;
            return r;
        };
        if (const auto q = split_qualified_name(name); q.has_value()) {
            if (imports_ == nullptr) {
                return std::nullopt;
            }
            if (ctx.is_local) {
                if (const auto* view = imports_->find_module_by_alias(q->alias); view != nullptr) {
                    if (const auto* g = (view->*view_find)(q->local); g != nullptr) {
                        return make(*g, false);
                    }
                }
                return std::nullopt;
            }
            if (ctx.owner_import_aliases == nullptr) {
                return std::nullopt;
            }
            const auto ait = ctx.owner_import_aliases->find(std::string(q->alias));
            if (ait == ctx.owner_import_aliases->end()) {
                return std::nullopt;  // Never treat an unknown owner alias as a module name.
            }
            const std::string canon_key = ait->second + "::" + std::string(q->local);
            if (const auto it = canonical.find(canon_key); it != canonical.end()) {
                const bool foreign_private = it->second.decl.visibility != Visibility::Public &&
                                             it->second.owner_module != ctx.owner_module;
                return make(it->second, foreign_private);
            }
            return std::nullopt;
        }

        if (ctx.is_local) {
            if (const auto it = locals.find(std::string(name)); it != locals.end()) {
                Resolved r;
                r.is_local = true;
                r.owner_module = mod_.module_name;
                r.decl = it->second;
                return r;
            }
            return std::nullopt;
        }

        // Unqualified inside an imported template: resolve strictly in ctx.owner_module.
        if (imports_ != nullptr) {
            const std::string canon_key = ctx.owner_module + "::" + std::string(name);
            if (const auto it = canonical.find(canon_key); it != canonical.end()) {
                return make(it->second, false);
            }
        }
        return std::nullopt;
    }

    std::optional<ResolvedGenericStruct> resolve_generic_struct(
        std::string_view name,
        const TemplateContext& ctx) const {
        static const std::unordered_map<std::string, ImportedGenericStruct> kEmpty;
        return resolve_generic_impl<ResolvedGenericStruct, ImportedGenericStruct>(
            name, ctx, imports_ != nullptr ? imports_->canonical_generic_structs : kEmpty,
            &ImportedModuleView::find_generic_struct, local_generic_structs_);
    }

    std::optional<ResolvedGenericFunc> resolve_generic_func(
        std::string_view callee_id,
        const TemplateContext& ctx) const {
        static const std::unordered_map<std::string, ImportedGenericFunc> kEmpty;
        return resolve_generic_impl<ResolvedGenericFunc, ImportedGenericFunc>(
            callee_id, ctx, imports_ != nullptr ? imports_->canonical_generic_funcs : kEmpty,
            &ImportedModuleView::find_generic_func, local_generic_funcs_);
    }

    // =========================================================================
    // Phase 1: Strict Validation
    // =========================================================================

    void push_ir_depth_diag(const std::string& path, uint32_t depth) {
        diags_.push_back(make_diag(
            ErrorCode::DepthLimitExceeded,
            "DepthLimitExceeded",
            path,
            "IR nesting depth exceeds kMaxIrDepth (" + std::to_string(kMaxIrDepth) +
                ") during monomorphization",
            "<= " + std::to_string(kMaxIrDepth),
            std::to_string(depth)));
    }

    // Generated specializations use the reserved prefix kMonomorphReservedPrefix; generic-using
    // modules may not declare identifiers carrying it, so reuse of a dependency specialization can
    // never be spoofed by a hand-written declaration.
    void validate_reserved_identifiers() {
        const auto check = [&](std::string_view ident, const std::string& path) {
            if (has_reserved_prefix(ident)) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "ReservedIdentifier",
                    path,
                    "Identifier '" + std::string(ident) + "' uses the reserved monomorphization prefix '" +
                        std::string(kMonomorphReservedPrefix) + "'",
                    "identifier not starting with '" + std::string(kMonomorphReservedPrefix) + "'",
                    std::string(ident)));
            }
        };
        for (size_t i = 0; i < mod_.structs.size(); ++i) {
            check(mod_.structs[i].name, "$.structs[" + std::to_string(i) + "].name");
        }
        for (size_t i = 0; i < mod_.enums.size(); ++i) {
            check(mod_.enums[i].name, "$.enums[" + std::to_string(i) + "].name");
        }
        for (size_t i = 0; i < mod_.globals.size(); ++i) {
            check(mod_.globals[i].id, "$.globals[" + std::to_string(i) + "].id");
            check(mod_.globals[i].name, "$.globals[" + std::to_string(i) + "].name");
        }
        for (size_t i = 0; i < mod_.externs.size(); ++i) {
            check(mod_.externs[i].id, "$.externs[" + std::to_string(i) + "].id");
        }
        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            check(mod_.functions[i].id, "$.functions[" + std::to_string(i) + "].id");
            check(mod_.functions[i].name, "$.functions[" + std::to_string(i) + "].name");
        }
    }

    void validate_type_params(const std::vector<std::string>& type_params,
                              const std::string& base_path,
                              std::unordered_set<std::string>& out_scope) {
        for (size_t i = 0; i < type_params.size(); ++i) {
            const std::string& tp = type_params[i];
            const std::string tpath = base_path + ".type_params[" + std::to_string(i) + "]";
            if (!is_valid_identifier(tp) || is_reserved_primitive_name(tp)) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "InvalidTypeParam",
                    tpath,
                    "Invalid type parameter name '" + tp + "'",
                    "non-primitive identifier [A-Za-z_][A-Za-z0-9_]*",
                    tp));
                continue;
            }
            if (!out_scope.insert(tp).second) {
                diags_.push_back(make_diag(
                    ErrorCode::DuplicateDefinition,
                    "InvalidTypeParam",
                    tpath,
                    "Duplicate type parameter '" + tp + "'",
                    "unique type parameter name",
                    tp));
            }
        }
    }

    void validate_type_refs(const TelosType& t,
                            const std::unordered_set<std::string>& scope,
                            const TemplateContext& ctx,
                            const std::string& path,
                            uint32_t depth = 0) {
        if (depth > kMaxTypeDepth) {
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                "DepthLimitExceeded",
                path,
                "Type nesting depth exceeds kMaxTypeDepth (" + std::to_string(kMaxTypeDepth) + ")",
                "<= " + std::to_string(kMaxTypeDepth),
                std::to_string(depth)));
            return;
        }
        switch (t.kind) {
            case TypeKind::TypeParam:
                if (!scope.contains(t.name)) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "UnknownTypeParam",
                        path,
                        "Type parameter '" + t.name + "' is not in scope",
                        "declared type parameter",
                        t.name));
                }
                return;
            case TypeKind::TypeApp: {
                const auto resolved = resolve_generic_struct(t.name, ctx);
                if (!resolved.has_value()) {
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownOp,
                        "UnknownGenericStruct",
                        path,
                        "Type application references unknown or non-generic struct '" + t.name + "'",
                        "declared generic struct",
                        t.name));
                } else if (t.type_args.size() != resolved->decl->type_params.size()) {
                    diags_.push_back(make_diag(
                        ErrorCode::ArityMismatch,
                        "TypeArgCountMismatch",
                        path,
                        "Generic struct '" + t.name + "' expects " +
                            std::to_string(resolved->decl->type_params.size()) +
                            " type argument(s), got " + std::to_string(t.type_args.size()),
                        std::to_string(resolved->decl->type_params.size()),
                        std::to_string(t.type_args.size())));
                }
                for (size_t i = 0; i < t.type_args.size(); ++i) {
                    validate_type_refs(
                        t.type_args[i], scope, ctx,
                        path + ".type_args[" + std::to_string(i) + "]", depth + 1);
                }
                return;
            }
            case TypeKind::Struct:
                if (const auto resolved = resolve_generic_struct(t.name, ctx); resolved.has_value()) {
                    diags_.push_back(make_diag(
                        ErrorCode::ArityMismatch,
                        "TypeArgCountMismatch",
                        path,
                        "Generic struct '" + t.name + "' requires " +
                            std::to_string(resolved->decl->type_params.size()) +
                            " type argument(s) via type_app",
                        std::to_string(resolved->decl->type_params.size()),
                        "0"));
                }
                return;
            case TypeKind::Result:
                if (t.elem) validate_type_refs(*t.elem, scope, ctx, path + ".ok", depth + 1);
                if (t.err_type) validate_type_refs(*t.err_type, scope, ctx, path + ".err", depth + 1);
                return;
            case TypeKind::Slice:
            case TypeKind::MutSlice:
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::StackBuf:
            case TypeKind::Mutex:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Vec:
                if (t.elem) validate_type_refs(*t.elem, scope, ctx, path + ".elem", depth + 1);
                return;
            case TypeKind::FnPtr:
                for (size_t i = 0; i < t.fn_params.size(); ++i) {
                    validate_type_refs(t.fn_params[i], scope, ctx,
                                       path + ".params[" + std::to_string(i) + "]", depth + 1);
                }
                if (t.elem) validate_type_refs(*t.elem, scope, ctx, path + ".ret", depth + 1);
                return;
            default:
                return;
        }
    }

    void validate_expr_refs(const Expr& expr,
                            const std::unordered_set<std::string>& scope,
                            const TemplateContext& ctx,
                            const std::string& path,
                            uint32_t depth = 0) {
        if (depth > kMaxIrDepth) {
            push_ir_depth_diag(path, depth);
            return;
        }
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Call>) {
                    const auto resolved = resolve_generic_func(node.callee_id, ctx);
                    if (resolved.has_value()) {
                        if (node.type_args.size() != resolved->decl->type_params.size()) {
                            diags_.push_back(make_diag(
                                ErrorCode::ArityMismatch,
                                "TypeArgCountMismatch",
                                path + ".type_args",
                                "Generic function '" + node.callee_id + "' expects " +
                                    std::to_string(resolved->decl->type_params.size()) +
                                    " type argument(s), got " +
                                    std::to_string(node.type_args.size()),
                                std::to_string(resolved->decl->type_params.size()),
                                std::to_string(node.type_args.size())));
                        }
                    } else if (!node.type_args.empty()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch,
                            "TypeArgCountMismatch",
                            path + ".type_args",
                            "Function '" + node.callee_id +
                                "' is not a generic function and accepts 0 type arguments, got " +
                                std::to_string(node.type_args.size()),
                            "0",
                            std::to_string(node.type_args.size())));
                    }
                    for (size_t i = 0; i < node.type_args.size(); ++i) {
                        validate_type_refs(
                            node.type_args[i], scope, ctx,
                            path + ".type_args[" + std::to_string(i) + "]");
                    }
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        validate_expr_refs(
                            node.args[i], scope, ctx,
                            path + ".args[" + std::to_string(i) + "]", depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    const auto resolved = resolve_generic_struct(node.type_name, ctx);
                    if (resolved.has_value()) {
                        if (node.type_args.size() != resolved->decl->type_params.size()) {
                            diags_.push_back(make_diag(
                                ErrorCode::ArityMismatch,
                                "TypeArgCountMismatch",
                                path + ".type_args",
                                "Generic struct '" + node.type_name + "' expects " +
                                    std::to_string(resolved->decl->type_params.size()) +
                                    " type argument(s), got " +
                                    std::to_string(node.type_args.size()),
                                std::to_string(resolved->decl->type_params.size()),
                                std::to_string(node.type_args.size())));
                        }
                    } else if (!node.type_args.empty()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch,
                            "TypeArgCountMismatch",
                            path + ".type_args",
                            "Struct '" + node.type_name +
                                "' is not a generic struct and accepts 0 type arguments, got " +
                                std::to_string(node.type_args.size()),
                            "0",
                            std::to_string(node.type_args.size())));
                    }
                    for (size_t i = 0; i < node.type_args.size(); ++i) {
                        validate_type_refs(
                            node.type_args[i], scope, ctx,
                            path + ".type_args[" + std::to_string(i) + "]");
                    }
                    for (size_t i = 0; i < node.field_values.size(); ++i) {
                        validate_expr_refs(
                            node.field_values[i], scope, ctx,
                            path + ".field_values[" + std::to_string(i) + "]", depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    if (const auto resolved = resolve_generic_func(node.callee_id, ctx);
                        resolved.has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "GenericSpawnTarget",
                            path + ".callee_id",
                            "Cannot spawn generic function '" + node.callee_id +
                                "' directly; wrap a concrete instantiation in a non-generic function",
                            "non-generic function",
                            node.callee_id));
                    }
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        validate_expr_refs(
                            node.args[i], scope, ctx,
                            path + ".args[" + std::to_string(i) + "]", depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (node.operand) validate_expr_refs(*node.operand, scope, ctx, path + ".operand", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (node.lhs) validate_expr_refs(*node.lhs, scope, ctx, path + ".lhs", depth + 1);
                    if (node.rhs) validate_expr_refs(*node.rhs, scope, ctx, path + ".rhs", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (node.base) validate_expr_refs(*node.base, scope, ctx, path + ".base", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    if (node.payload) validate_expr_refs(*node.payload, scope, ctx, path + ".payload", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> || std::is_same_v<T, Expr::ErrExpr>) {
                    validate_type_refs(node.ok_type, scope, ctx, path + ".ok_type");
                    validate_type_refs(node.err_type, scope, ctx, path + ".err_type");
                    if (node.value) validate_expr_refs(*node.value, scope, ctx, path + ".value", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (node.slice) validate_expr_refs(*node.slice, scope, ctx, path + ".slice", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (node.slice) validate_expr_refs(*node.slice, scope, ctx, path + ".slice", depth + 1);
                    if (node.index) validate_expr_refs(*node.index, scope, ctx, path + ".index", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    validate_type_refs(node.target_type, scope, ctx, path + ".target_type");
                    if (node.slice) validate_expr_refs(*node.slice, scope, ctx, path + ".slice", depth + 1);
                    if (node.offset) validate_expr_refs(*node.offset, scope, ctx, path + ".offset", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    if (node.slice) validate_expr_refs(*node.slice, scope, ctx, path + ".slice", depth + 1);
                    if (node.start) validate_expr_refs(*node.start, scope, ctx, path + ".start", depth + 1);
                    if (node.len) validate_expr_refs(*node.len, scope, ctx, path + ".len", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (node.operand) validate_expr_refs(*node.operand, scope, ctx, path + ".operand", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::Cast> || std::is_same_v<T, Expr::BitCast>) {
                    validate_type_refs(node.target_type, scope, ctx, path + ".target_type");
                    if (node.operand) validate_expr_refs(*node.operand, scope, ctx, path + ".operand", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                    if (node.value) validate_expr_refs(*node.value, scope, ctx, path + ".value", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                    if (node.len) validate_expr_refs(*node.len, scope, ctx, path + ".len", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                    if (node.cap) validate_expr_refs(*node.cap, scope, ctx, path + ".cap", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                    if (node.len) validate_expr_refs(*node.len, scope, ctx, path + ".len", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                     std::is_same_v<T, Expr::ArenaCap>) {
                    if (node.arena) validate_expr_refs(*node.arena, scope, ctx, path + ".arena", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (node.buf) validate_expr_refs(*node.buf, scope, ctx, path + ".buf", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::MutexNew> || std::is_same_v<T, Expr::AtomicNew>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                    if (node.init) validate_expr_refs(*node.init, scope, ctx, path + ".init", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (node.target) validate_expr_refs(*node.target, scope, ctx, path + ".target", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if (node.target) validate_expr_refs(*node.target, scope, ctx, path + ".target", depth + 1);
                    if (node.delta) validate_expr_refs(*node.delta, scope, ctx, path + ".delta", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (node.target) validate_expr_refs(*node.target, scope, ctx, path + ".target", depth + 1);
                    if (node.expected) validate_expr_refs(*node.expected, scope, ctx, path + ".expected", depth + 1);
                    if (node.desired) validate_expr_refs(*node.desired, scope, ctx, path + ".desired", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                    validate_type_refs(node.fn_ptr_type, scope, ctx, path + ".fn_ptr_type");
                } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                    if (node.operand) validate_expr_refs(*node.operand, scope, ctx, path + ".operand", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                    if (node.callee) validate_expr_refs(*node.callee, scope, ctx, path + ".callee", depth + 1);
                    for (size_t j = 0; j < node.args.size(); ++j) {
                        validate_expr_refs(node.args[j], scope, ctx,
                                           path + ".args[" + std::to_string(j) + "]", depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                    if (node.condvar) validate_expr_refs(*node.condvar, scope, ctx, path + ".condvar", depth + 1);
                    if (node.mutex) validate_expr_refs(*node.mutex, scope, ctx, path + ".mutex", depth + 1);
                    if (node.timeout_ns) validate_expr_refs(*node.timeout_ns, scope, ctx, path + ".timeout_ns", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                    if (node.init) validate_expr_refs(*node.init, scope, ctx, path + ".init", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                    if (node.value) validate_expr_refs(*node.value, scope, ctx, path + ".value", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArcClone> ||
                                     std::is_same_v<T, Expr::ArcDeref> ||
                                     std::is_same_v<T, Expr::ArcStrongCount>) {
                    if (node.arc) validate_expr_refs(*node.arc, scope, ctx, path + ".arc", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap> ||
                                     std::is_same_v<T, Expr::VecPop> || std::is_same_v<T, Expr::VecAsSlice> ||
                                     std::is_same_v<T, Expr::VecAsMutSlice>) {
                    if (node.vec) validate_expr_refs(*node.vec, scope, ctx, path + ".vec", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                    if (node.vec) validate_expr_refs(*node.vec, scope, ctx, path + ".vec", depth + 1);
                    if (node.value) validate_expr_refs(*node.value, scope, ctx, path + ".value", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                     std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                    if (node.vec) validate_expr_refs(*node.vec, scope, ctx, path + ".vec", depth + 1);
                    if (node.index) validate_expr_refs(*node.index, scope, ctx, path + ".index", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                    if (node.value) validate_expr_refs(*node.value, scope, ctx, path + ".value", depth + 1);
                    if (node.drop_fn) validate_expr_refs(*node.drop_fn, scope, ctx, path + ".drop_fn", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                    if (node.arc) validate_expr_refs(*node.arc, scope, ctx, path + ".arc", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                     std::is_same_v<T, Expr::ArcCloneRaw>) {
                    validate_type_refs(node.elem_type, scope, ctx, path + ".elem_type");
                    if (node.raw) validate_expr_refs(*node.raw, scope, ctx, path + ".raw", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                    if (node.target) validate_expr_refs(*node.target, scope, ctx, path + ".target", depth + 1);
                    if (node.delta) validate_expr_refs(*node.delta, scope, ctx, path + ".delta", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                    if (node.target) validate_expr_refs(*node.target, scope, ctx, path + ".target", depth + 1);
                    if (node.value) validate_expr_refs(*node.value, scope, ctx, path + ".value", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                    if (node.operand) validate_expr_refs(*node.operand, scope, ctx, path + ".operand", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                    if (node.ptr) validate_expr_refs(*node.ptr, scope, ctx, path + ".ptr", depth + 1);
                    if (node.len) validate_expr_refs(*node.len, scope, ctx, path + ".len", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                    if (node.slice) validate_expr_refs(*node.slice, scope, ctx, path + ".slice", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                    if (node.align) validate_expr_refs(*node.align, scope, ctx, path + ".align", depth + 1);
                    if (node.size) validate_expr_refs(*node.size, scope, ctx, path + ".size", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                    if (node.operand) validate_expr_refs(*node.operand, scope, ctx, path + ".operand", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                    if (node.a) validate_expr_refs(*node.a, scope, ctx, path + ".a", depth + 1);
                    if (node.b) validate_expr_refs(*node.b, scope, ctx, path + ".b", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                    if (node.slice) validate_expr_refs(*node.slice, scope, ctx, path + ".slice", depth + 1);
                    if (node.needle) validate_expr_refs(*node.needle, scope, ctx, path + ".needle", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                    if (node.vec) validate_expr_refs(*node.vec, scope, ctx, path + ".vec", depth + 1);
                    if (node.additional) validate_expr_refs(*node.additional, scope, ctx, path + ".additional", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                    if (node.vec) validate_expr_refs(*node.vec, scope, ctx, path + ".vec", depth + 1);
                    if (node.src) validate_expr_refs(*node.src, scope, ctx, path + ".src", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                    validate_type_refs(node.target_type, scope, ctx, path + ".target_type");
                    if (node.slice) validate_expr_refs(*node.slice, scope, ctx, path + ".slice", depth + 1);
                    if (node.offset) validate_expr_refs(*node.offset, scope, ctx, path + ".offset", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                    if (node.slice) validate_expr_refs(*node.slice, scope, ctx, path + ".slice", depth + 1);
                    if (node.offset) validate_expr_refs(*node.offset, scope, ctx, path + ".offset", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                    if (node.ptr) validate_expr_refs(*node.ptr, scope, ctx, path + ".ptr", depth + 1);
                    if (node.byte_offset) validate_expr_refs(*node.byte_offset, scope, ctx, path + ".byte_offset", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                    if (node.ptr) validate_expr_refs(*node.ptr, scope, ctx, path + ".ptr", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                    validate_type_refs(node.value_type, scope, ctx, path + ".value_type");
                    if (node.ptr) validate_expr_refs(*node.ptr, scope, ctx, path + ".ptr", depth + 1);
                } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                    validate_type_refs(node.target_type, scope, ctx, path + ".target_type");
                }
            },
            expr.node);
    }

    void validate_stmts_refs(const std::vector<Stmt>& stmts,
                             const std::unordered_set<std::string>& scope,
                             const TemplateContext& ctx,
                             const std::string& path,
                             uint32_t depth = 0) {
        if (depth > kMaxIrDepth) {
            push_ir_depth_diag(path, depth);
            return;
        }
        for (size_t i = 0; i < stmts.size(); ++i) {
            const std::string spath = path + "[" + std::to_string(i) + "]";
            std::visit(
                [&](const auto& node) {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        validate_type_refs(node.type, scope, ctx, spath + ".type");
                        if (node.init.has_value()) {
                            validate_expr_refs(*node.init, scope, ctx, spath + ".init");
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        validate_expr_refs(node.cond, scope, ctx, spath + ".cond");
                        validate_stmts_refs(node.then_body, scope, ctx, spath + ".then_body", depth + 1);
                        validate_stmts_refs(node.else_body, scope, ctx, spath + ".else_body", depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        validate_expr_refs(node.cond, scope, ctx, spath + ".cond");
                        for (size_t j = 0; j < node.invariants.size(); ++j) {
                            validate_expr_refs(node.invariants[j], scope, ctx,
                                               spath + ".invariants[" + std::to_string(j) + "]");
                        }
                        if (node.decreases.has_value()) {
                            validate_expr_refs(*node.decreases, scope, ctx, spath + ".decreases");
                        }
                        validate_stmts_refs(node.body, scope, ctx, spath + ".body", depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        if (node.value.has_value()) {
                            validate_expr_refs(*node.value, scope, ctx, spath + ".value");
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        validate_expr_refs(node.expr, scope, ctx, spath + ".expr");
                    } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                         std::is_same_v<T, Stmt::DerefAssign>) {
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        validate_expr_refs(node.scrutinee, scope, ctx, spath + ".scrutinee");
                        for (size_t j = 0; j < node.arms.size(); ++j) {
                            validate_stmts_refs(node.arms[j].body, scope, ctx,
                                                spath + ".arms[" + std::to_string(j) + "].body",
                                                depth + 1);
                        }
                    } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                        validate_expr_refs(node.index, scope, ctx, spath + ".index");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                        validate_type_refs(node.value_type, scope, ctx, spath + ".value_type");
                        validate_expr_refs(node.offset, scope, ctx, spath + ".offset");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                        validate_expr_refs(node.dst, scope, ctx, spath + ".dst");
                        validate_expr_refs(node.dst_ofs, scope, ctx, spath + ".dst_ofs");
                        validate_expr_refs(node.src, scope, ctx, spath + ".src");
                        validate_expr_refs(node.src_ofs, scope, ctx, spath + ".src_ofs");
                        validate_expr_refs(node.len, scope, ctx, spath + ".len");
                    } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                        validate_expr_refs(node.target, scope, ctx, spath + ".target");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                        validate_expr_refs(node.mutex_expr, scope, ctx, spath + ".mutex_expr");
                        validate_stmts_refs(node.body, scope, ctx, spath + ".body", depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                        validate_expr_refs(node.condvar, scope, ctx, spath + ".condvar");
                        validate_expr_refs(node.mutex, scope, ctx, spath + ".mutex");
                    } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                        validate_expr_refs(node.condvar, scope, ctx, spath + ".condvar");
                    } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                         std::is_same_v<T, Stmt::WithWriteLock>) {
                        validate_expr_refs(node.rwlock_expr, scope, ctx, spath + ".rwlock_expr");
                        validate_stmts_refs(node.body, scope, ctx, spath + ".body", depth + 1);
                    } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                        validate_expr_refs(node.vec, scope, ctx, spath + ".vec");
                        validate_expr_refs(node.index, scope, ctx, spath + ".index");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                        validate_expr_refs(node.vec, scope, ctx, spath + ".vec");
                    } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                        validate_expr_refs(node.ptr, scope, ctx, spath + ".ptr");
                    } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                        validate_expr_refs(node.dst, scope, ctx, spath + ".dst");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                        validate_expr_refs(node.vec, scope, ctx, spath + ".vec");
                        validate_expr_refs(node.new_len, scope, ctx, spath + ".new_len");
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe>) {
                        validate_type_refs(node.value_type, scope, ctx, spath + ".value_type");
                        validate_expr_refs(node.offset, scope, ctx, spath + ".offset");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreU16>) {
                        validate_expr_refs(node.offset, scope, ctx, spath + ".offset");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                        validate_expr_refs(node.ns, scope, ctx, spath + ".ns");
                    } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr>) {
                        validate_expr_refs(node.ptr, scope, ctx, spath + ".ptr");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    } else if constexpr (std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                        validate_type_refs(node.value_type, scope, ctx, spath + ".value_type");
                        validate_expr_refs(node.ptr, scope, ctx, spath + ".ptr");
                        validate_expr_refs(node.value, scope, ctx, spath + ".value");
                    }
                },
                stmts[i].node);
        }
    }

    void validate_all_decls() {
        const std::unordered_set<std::string> empty_scope;

        if (uses_v6_features(mod_)) {
            validate_reserved_identifiers();
        }

        for (size_t i = 0; i < mod_.structs.size(); ++i) {
            const auto& s = mod_.structs[i];
            const std::string spath = "$.structs[" + std::to_string(i) + "]";
            std::unordered_set<std::string> scope;
            validate_type_params(s.type_params, spath, scope);
            for (size_t j = 0; j < s.fields.size(); ++j) {
                validate_type_refs(s.fields[j].type, scope, root_ctx_,
                                   spath + ".fields[" + std::to_string(j) + "].type");
            }
            for (size_t j = 0; j < s.invariants.size(); ++j) {
                validate_expr_refs(s.invariants[j], scope, root_ctx_,
                                   spath + ".invariants[" + std::to_string(j) + "]");
            }
        }

        for (size_t i = 0; i < mod_.enums.size(); ++i) {
            const auto& e = mod_.enums[i];
            const std::string epath = "$.enums[" + std::to_string(i) + "]";
            for (size_t j = 0; j < e.variants.size(); ++j) {
                if (e.variants[j].payload.has_value()) {
                    validate_type_refs(*e.variants[j].payload, empty_scope, root_ctx_,
                                       epath + ".variants[" + std::to_string(j) + "].payload");
                }
            }
        }

        for (size_t i = 0; i < mod_.globals.size(); ++i) {
            const auto& g = mod_.globals[i];
            const std::string gpath = "$.globals[" + std::to_string(i) + "]";
            validate_type_refs(g.type, empty_scope, root_ctx_, gpath + ".type");
            validate_expr_refs(g.init, empty_scope, root_ctx_, gpath + ".init");
        }

        for (size_t i = 0; i < mod_.externs.size(); ++i) {
            const auto& ext = mod_.externs[i];
            const std::string epath = "$.externs[" + std::to_string(i) + "]";
            for (size_t j = 0; j < ext.params.size(); ++j) {
                validate_type_refs(ext.params[j].type, empty_scope, root_ctx_,
                                   epath + ".params[" + std::to_string(j) + "].type");
            }
            validate_type_refs(ext.ret_type, empty_scope, root_ctx_, epath + ".ret_type");
            for (size_t j = 0; j < ext.requires_exprs.size(); ++j) {
                validate_expr_refs(ext.requires_exprs[j], empty_scope, root_ctx_,
                                   epath + ".requires[" + std::to_string(j) + "]");
            }
            for (size_t j = 0; j < ext.ensures_exprs.size(); ++j) {
                validate_expr_refs(ext.ensures_exprs[j], empty_scope, root_ctx_,
                                   epath + ".ensures[" + std::to_string(j) + "]");
            }
        }

        for (size_t i = 0; i < mod_.functions.size(); ++i) {
            const auto& fn = mod_.functions[i];
            const std::string fpath = "$.functions[" + std::to_string(i) + "]";
            std::unordered_set<std::string> scope;
            validate_type_params(fn.type_params, fpath, scope);
            if (!fn.type_params.empty() && fn.export_c) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "GenericExportCNotAllowed",
                    fpath + ".export_c",
                    "Generic function '" + fn.name +
                        "' cannot have export_c = true (C ABI does not support generic templates; wrap a concrete instantiation instead)",
                    "false",
                    "true"));
            }
            for (size_t j = 0; j < fn.params.size(); ++j) {
                validate_type_refs(fn.params[j].type, scope, root_ctx_,
                                   fpath + ".params[" + std::to_string(j) + "].type");
            }
            validate_type_refs(fn.ret_type, scope, root_ctx_, fpath + ".ret_type");
            for (size_t j = 0; j < fn.requires_exprs.size(); ++j) {
                validate_expr_refs(fn.requires_exprs[j], scope, root_ctx_,
                                   fpath + ".requires[" + std::to_string(j) + "]");
            }
            for (size_t j = 0; j < fn.ensures_exprs.size(); ++j) {
                validate_expr_refs(fn.ensures_exprs[j], scope, root_ctx_,
                                   fpath + ".ensures[" + std::to_string(j) + "]");
            }
            if (fn.decreases_expr.has_value()) {
                validate_expr_refs(*fn.decreases_expr, scope, root_ctx_, fpath + ".decreases");
            }
            validate_stmts_refs(fn.body, scope, root_ctx_, fpath + ".body");
        }

        for (size_t i = 0; i < mod_.tests.size(); ++i) {
            const auto& t = mod_.tests[i];
            const std::string tpath = "$.tests[" + std::to_string(i) + "]";
            if (const auto resolved = resolve_generic_func(t.target_fn_id, root_ctx_);
                resolved.has_value()) {
                diags_.push_back(make_diag(
                    ErrorCode::DomainValidationFailed,
                    "GenericTestTarget",
                    tpath + ".target_fn_id",
                    "Test '" + t.id + "' cannot target generic function '" + t.target_fn_id +
                        "' directly; test a concrete wrapper function",
                    "non-generic function id",
                    t.target_fn_id));
            }
            for (size_t j = 0; j < t.args.size(); ++j) {
                validate_expr_refs(t.args[j], empty_scope, root_ctx_,
                                   tpath + ".args[" + std::to_string(j) + "]");
            }
            if (t.expected_ret.has_value()) {
                validate_expr_refs(*t.expected_ret, empty_scope, root_ctx_, tpath + ".expected_ret");
            }
        }
    }

    // =========================================================================
    // Phase 2: Demand-Driven Substitution & Monomorphization
    // =========================================================================

    // -------------------------------------------------------------------------
    // Canonical, owner-scoped type identities & injective specialization names
    // -------------------------------------------------------------------------

    // Canonical (module_name, local_name) identity of a nominal type name written in ROOT scope.
    // Root module's own types are tagged with the root module name, so a dependency's encoding of
    // its own types equals the root's encoding of the same (imported) types.
    std::pair<std::string, std::string> canonical_nominal(std::string_view name) const {
        if (const auto q = split_qualified_name(name); q.has_value()) {
            if (imports_ != nullptr) {
                if (const auto* view = imports_->find_module_by_alias(q->alias); view != nullptr) {
                    return {view->module_name, std::string(q->local)};
                }
            }
            return {std::string(q->alias), std::string(q->local)};
        }
        return {mod_.module_name, std::string(name)};
    }

    // Prefix-free canonical encoding of a concrete (root-scope) type. Never truncates: fails with
    // DepthExceeded / LengthExceeded instead.
    MangleStatus append_canonical_type(std::string& out, const TelosType& t, uint32_t depth) const {
        if (depth > kMaxTypeDepth) {
            return MangleStatus::DepthExceeded;
        }
        if (out.size() > kMaxMonomorphNameLength) {
            return MangleStatus::LengthExceeded;
        }
        if (const char* prim = primitive_mangle_code(t.kind); prim != nullptr) {
            out.append(prim);
        } else if (const char* wrap = wrapper_mangle_code(t.kind); wrap != nullptr) {
            out.append(wrap);
            if (t.elem) {
                if (const auto st = append_canonical_type(out, *t.elem, depth + 1); st != MangleStatus::Ok) {
                    return st;
                }
            } else {
                out.append("void");
            }
        } else {
            switch (t.kind) {
                case TypeKind::Struct:
                case TypeKind::Enum: {
                    const auto [m, l] = canonical_nominal(t.name);
                    out.append(t.kind == TypeKind::Struct ? "NS" : "NE");
                    append_segment(out, m);
                    append_segment(out, l);
                    break;
                }
                case TypeKind::Handle:
                    out.append(t.is_linear ? "NLH" : "NH");
                    append_segment(out, t.name);
                    break;
                case TypeKind::StackBuf: {
                    out.append("SB");
                    out.append(std::to_string(t.array_len));
                    out.push_back('_');
                    if (t.elem) {
                        if (const auto st = append_canonical_type(out, *t.elem, depth + 1);
                            st != MangleStatus::Ok) {
                            return st;
                        }
                    } else {
                        out.append("void");
                    }
                    break;
                }
                case TypeKind::Arena:
                    out.append("arena");
                    break;
                case TypeKind::CondVar:
                    out.append("condvar");
                    break;
                case TypeKind::FnPtr: {
                    out.append("Fn_");
                    out.append(std::to_string(t.fn_params.size()));
                    for (const auto& pt : t.fn_params) {
                        out.push_back('_');
                        if (const auto st = append_canonical_type(out, pt, depth + 1); st != MangleStatus::Ok) {
                            return st;
                        }
                    }
                    out.append("_R_");
                    if (t.elem) {
                        if (const auto st = append_canonical_type(out, *t.elem, depth + 1); st != MangleStatus::Ok) {
                            return st;
                        }
                    } else {
                        out.append("void");
                    }
                    out.append("_E");
                    out.append(std::to_string(t.fn_effects));
                    break;
                }
                case TypeKind::Result: {
                    out.append("Res_");
                    for (const auto* part : {t.elem.get(), t.err_type.get()}) {
                        if (part != nullptr) {
                            if (const auto st = append_canonical_type(out, *part, depth + 1);
                                st != MangleStatus::Ok) {
                                return st;
                            }
                        } else {
                            out.append("void");
                        }
                        out.push_back('_');
                    }
                    break;
                }
                case TypeKind::TypeParam:
                    out.append("TP");
                    append_segment(out, t.name);
                    break;
                case TypeKind::TypeApp: {
                    out.append("TA");
                    append_segment(out, t.name);
                    out.append(std::to_string(t.type_args.size()));
                    for (const auto& ta : t.type_args) {
                        out.push_back('_');
                        if (const auto st = append_canonical_type(out, ta, depth + 1); st != MangleStatus::Ok) {
                            return st;
                        }
                    }
                    break;
                }
                default:
                    out.append("void");
                    break;
            }
        }
        return out.size() > kMaxMonomorphNameLength ? MangleStatus::LengthExceeded : MangleStatus::Ok;
    }

    // Injective specialization name:
    //   "__tg" <S|F> <len>_<owner_module> <len>_<template> <arity> ("_" <canonical type>)*
    // The same string is the cache key, so equal names <=> same template + same canonical args.
    std::optional<std::string> mangle_specialization(char kind,
                                                     const std::string& owner_module,
                                                     const std::string& template_name,
                                                     const std::vector<TelosType>& args,
                                                     const std::string& display,
                                                     const std::string& tmpl_key,
                                                     const std::string& path) {
        std::string out(kMonomorphReservedPrefix);
        out.push_back(kind);
        append_segment(out, owner_module);
        append_segment(out, template_name);
        out.append(std::to_string(args.size()));
        MangleStatus st = MangleStatus::Ok;
        for (const auto& a : args) {
            out.push_back('_');
            st = append_canonical_type(out, a, 0);
            if (st != MangleStatus::Ok) {
                break;
            }
        }
        if (st == MangleStatus::Ok && out.size() > kMaxMonomorphNameLength) {
            st = MangleStatus::LengthExceeded;
        }
        if (st == MangleStatus::Ok) {
            return out;
        }
        if (st == MangleStatus::DepthExceeded) {
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                "MonomorphizationDepthExceeded",
                path,
                "Type argument of '" + display + "' exceeds kMaxTypeDepth (" +
                    std::to_string(kMaxTypeDepth) + ")",
                "<= " + std::to_string(kMaxTypeDepth),
                "> " + std::to_string(kMaxTypeDepth)));
        } else {
            diags_.push_back(make_diag(
                ErrorCode::DomainValidationFailed,
                "MonomorphizationLimitExceeded",
                path,
                "Specialization name of '" + display + "' exceeds maximum length (" +
                    std::to_string(kMaxMonomorphNameLength) + " bytes)",
                "<= " + std::to_string(kMaxMonomorphNameLength),
                "> " + std::to_string(kMaxMonomorphNameLength)));
            if (is_active_cycle(tmpl_key)) {
                diags_.push_back(make_diag(
                    ErrorCode::DepthLimitExceeded,
                    "MonomorphizationCycle",
                    path,
                    "Polymorphic recursion / monomorphization cycle while instantiating '" + display +
                        "' (type arguments grow without bound)",
                    "finite set of specializations",
                    display));
            }
        }
        return std::nullopt;
    }

    // -------------------------------------------------------------------------
    // Owner-scoped resolution of non-generic symbols inside imported templates
    // -------------------------------------------------------------------------

    void push_owner_ref_diag(const char* code,
                             const TemplateContext& ctx,
                             std::string_view sym,
                             const std::string& owner,
                             const std::string& detail,
                             const std::string& path) {
        diags_.push_back(make_diag(
            ErrorCode::DomainValidationFailed,
            code,
            path,
            "Generic '" + ctx.template_desc + "' (owner module '" + ctx.owner_module +
                "') references symbol '" + std::string(sym) + "' of module '" + owner + "': " + detail,
            "public symbol reachable from instantiating module '" + mod_.module_name + "'",
            std::string(sym)));
    }

    // Resolve `sym` (as written inside an imported template) STRICTLY in the owner module's scope
    // and return the equivalent root-scope reference. Never falls back to the bare name; failures
    // emit GenericBodyReferences{Private,Unreachable,Unresolved}Symbol and return `sym` (poisoned).
    std::string resolve_in_owner(std::string_view sym,
                                 OwnerSymKind kind,
                                 const TemplateContext& ctx,
                                 const std::string& path) {
        if (ctx.is_local) {
            return std::string(sym);
        }
        std::string target_mod;
        std::string local;
        if (const auto q = split_qualified_name(sym); q.has_value()) {
            const auto* aliases = ctx.owner_import_aliases;
            const auto ait = aliases != nullptr ? aliases->find(std::string(q->alias))
                                                : std::unordered_map<std::string, std::string>::const_iterator{};
            if (aliases == nullptr || ait == aliases->end()) {
                push_owner_ref_diag("GenericBodyReferencesUnresolvedSymbol", ctx, sym, ctx.owner_module,
                                    "alias '" + std::string(q->alias) + "' is not imported by the owner module",
                                    path);
                return std::string(sym);
            }
            target_mod = ait->second;
            local = std::string(q->local);
        } else {
            target_mod = ctx.owner_module;
            local = std::string(sym);
        }

        const ModuleDeclIndex* decls = nullptr;
        if (imports_ != nullptr) {
            if (const auto it = imports_->module_decls.find(target_mod); it != imports_->module_decls.end()) {
                decls = &it->second;
            }
        }
        std::optional<Visibility> vis;
        bool is_extern = false;
        if (decls != nullptr) {
            const auto find_in = [&](const std::unordered_map<std::string, Visibility>& m) {
                if (const auto it = m.find(local); it != m.end()) {
                    vis = it->second;
                    return true;
                }
                return false;
            };
            switch (kind) {
                case OwnerSymKind::Type:
                    if (!find_in(decls->structs)) find_in(decls->enums);
                    break;
                case OwnerSymKind::Func:
                    if (!find_in(decls->funcs) && find_in(decls->externs)) is_extern = true;
                    break;
                case OwnerSymKind::Global:
                    find_in(decls->globals);
                    break;
            }
        }
        if (!vis.has_value()) {
            push_owner_ref_diag("GenericBodyReferencesUnresolvedSymbol", ctx, sym, target_mod,
                                "no such declaration in module '" + target_mod + "'", path);
            return std::string(sym);
        }
        if (is_extern || *vis != Visibility::Public) {
            push_owner_ref_diag("GenericBodyReferencesPrivateSymbol", ctx, sym, target_mod,
                                std::string(is_extern ? "extern declaration" : "private symbol") +
                                    " of module '" + target_mod +
                                    "' cannot be referenced from a specialization emitted into module '" +
                                    mod_.module_name + "' (make it public or wrap it in a public function)",
                                path);
            return std::string(sym);
        }
        const std::string root_alias = find_root_alias_for_module(target_mod);
        const ImportedModuleView* view =
            root_alias.empty() ? nullptr : imports_->find_module_by_alias(root_alias);
        bool exported = false;
        if (view != nullptr) {
            switch (kind) {
                case OwnerSymKind::Type:
                    exported = view->find_struct(local) != nullptr || view->find_enum(local) != nullptr;
                    break;
                case OwnerSymKind::Func:
                    exported = view->find_func(local) != nullptr;
                    break;
                case OwnerSymKind::Global:
                    exported = view->find_global(local) != nullptr;
                    break;
            }
        }
        if (!exported) {
            push_owner_ref_diag("GenericBodyReferencesUnreachableSymbol", ctx, sym, target_mod,
                                "instantiating module '" + mod_.module_name +
                                    "' does not import it (add (import \"" + target_mod +
                                    "\") exposing this symbol)",
                                path);
            return std::string(sym);
        }
        return root_alias + "::" + local;
    }

    bool is_bound_local(const std::string& name) const {
        for (auto it = local_scopes_.rbegin(); it != local_scopes_.rend(); ++it) {
            if (it->contains(name)) {
                return true;
            }
        }
        return false;
    }

    // Variable-like reference (Var, borrow targets, assignment targets, join handles).
    std::string resolve_var_name(const std::string& name,
                                 const TemplateContext& ctx,
                                 const std::string& path) {
        if (ctx.is_local) {
            return name;
        }
        if (name.find("::") == std::string::npos && is_bound_local(name)) {
            return name;
        }
        return resolve_in_owner(name, OwnerSymKind::Global, ctx, path);
    }

    void push_foreign_private_template_diag(const TemplateContext& ctx,
                                            std::string_view sym,
                                            const std::string& owner,
                                            const std::string& path) {
        push_owner_ref_diag("GenericBodyReferencesPrivateSymbol", ctx, sym, owner,
                            "private generic template of another module", path);
    }

    static constexpr const char* kPoisonName = "__tg_invalid";

    TemplateContext make_child_ctx(bool is_local,
                                   const std::string& owner_module,
                                   const std::string& tmpl_name,
                                   const std::unordered_map<std::string, std::string>* aliases) const {
        TemplateContext c;
        c.is_local = is_local;
        c.owner_module = owner_module;
        c.template_desc = owner_module + "::" + tmpl_name;
        c.owner_import_aliases = aliases;
        return c;
    }

    bool check_mono_limits(const std::string& kind_desc,
                           const std::string& display,
                           const std::string& tmpl_key,
                           const std::string& path,
                           uint32_t mono_depth) {
        if (mono_depth > kMaxMonomorphDepth) {
            const bool is_cycle = is_active_cycle(tmpl_key);
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                is_cycle ? "MonomorphizationCycle" : "MonomorphizationDepthExceeded",
                path,
                std::string(is_cycle ? "Polymorphic recursion / monomorphization cycle"
                                     : "Monomorphization nesting depth exceeded") +
                    " while instantiating " + kind_desc + " '" + display + "' (depth > " +
                    std::to_string(kMaxMonomorphDepth) + ")",
                "<= " + std::to_string(kMaxMonomorphDepth),
                std::to_string(mono_depth)));
            return false;
        }
        if (total_instantiations_ >= kMaxMonomorphInstantiations) {
            diags_.push_back(make_diag(
                ErrorCode::DomainValidationFailed,
                "MonomorphizationLimitExceeded",
                path,
                "Total generic specializations exceeded maximum limit (" +
                    std::to_string(kMaxMonomorphInstantiations) + ")",
                "<= " + std::to_string(kMaxMonomorphInstantiations),
                std::to_string(total_instantiations_ + 1)));
            return false;
        }
        return true;
    }

    std::string instantiate_struct(const ResolvedGenericStruct& resolved,
                                   const std::vector<TelosType>& concrete_args,
                                   const std::string& path,
                                   uint32_t mono_depth) {
        if (!diags_.empty()) {
            return kPoisonName;  // Fail fast: no further specialization work after the first error.
        }
        const std::string display = resolved.owner_module + "::" + resolved.decl->name;
        const std::string tmpl_key = "struct:" + display;
        const auto mangled = mangle_specialization(
            'S', resolved.owner_module, resolved.decl->name, concrete_args, display, tmpl_key, path);
        if (!mangled.has_value()) {
            return kPoisonName;
        }
        if (const auto it = struct_cache_.find(*mangled); it != struct_cache_.end()) {
            return it->second;
        }

        // Reuse the owner's own emitted specialization (exact template + exact canonical args,
        // reserved unforgeable name) so cross-module signatures stay nominally identical.
        if (!resolved.is_local && imports_ != nullptr) {
            const std::string root_alias = find_root_alias_for_module(resolved.owner_module);
            if (!root_alias.empty()) {
                if (const auto* view = imports_->find_module_by_alias(root_alias);
                    view != nullptr && view->find_struct(*mangled) != nullptr) {
                    const std::string qualified = root_alias + "::" + *mangled;
                    struct_cache_.emplace(*mangled, qualified);
                    return qualified;
                }
            }
        }

        if (!check_mono_limits("struct", display, tmpl_key, path, mono_depth)) {
            return kPoisonName;
        }

        const std::string& mangled_name = *mangled;
        if (existing_struct_names_.contains(mangled_name) ||
            existing_enum_names_.contains(mangled_name) ||
            generated_struct_names_.contains(mangled_name)) {
            diags_.push_back(make_diag(
                ErrorCode::DuplicateDefinition,
                "MonomorphizationNameCollision",
                path,
                "Monomorphized struct name '" + mangled_name +
                    "' collides with an existing declaration",
                "distinct struct name",
                mangled_name));
            return kPoisonName;
        }

        ++total_instantiations_;
        generated_struct_names_.insert(mangled_name);
        // Insert into cache BEFORE recursing so self-referential (e.g. Box<Node<T>>) terminates!
        struct_cache_.emplace(mangled_name, mangled_name);

        SubstMap subst;
        subst.reserve(resolved.decl->type_params.size());
        for (size_t i = 0; i < resolved.decl->type_params.size(); ++i) {
            subst.emplace(resolved.decl->type_params[i], concrete_args[i]);
        }

        const TemplateContext child_ctx = make_child_ctx(
            resolved.is_local, resolved.owner_module, resolved.decl->name, resolved.owner_import_aliases);

        ++active_template_counts_[tmpl_key];

        auto saved_scopes = std::move(local_scopes_);
        local_scopes_.clear();
        if (!child_ctx.is_local) {
            local_scopes_.emplace_back();
            for (const auto& f : resolved.decl->fields) {
                local_scopes_.back().insert(f.name);
            }
        }

        StructDecl specialized;
        specialized.name = mangled_name;
        specialized.visibility = resolved.is_local ? resolved.decl->visibility : Visibility::Public;
        specialized.align_bytes = resolved.decl->align_bytes;
        specialized.is_linear = resolved.decl->is_linear;
        specialized.repr_c = resolved.decl->repr_c;
        specialized.fields.reserve(resolved.decl->fields.size());
        for (size_t i = 0; i < resolved.decl->fields.size(); ++i) {
            FieldDecl fd;
            fd.name = resolved.decl->fields[i].name;
            fd.type = substitute_type(
                resolved.decl->fields[i].type, subst, child_ctx,
                path + ".field(" + fd.name + ")", 0, mono_depth + 1);
            fd.align_bytes = resolved.decl->fields[i].align_bytes;
            specialized.fields.push_back(std::move(fd));
        }
        specialized.invariants.reserve(resolved.decl->invariants.size());
        for (size_t i = 0; i < resolved.decl->invariants.size(); ++i) {
            specialized.invariants.push_back(substitute_expr(
                resolved.decl->invariants[i], subst, child_ctx,
                path + ".invariants[" + std::to_string(i) + "]", 0, mono_depth + 1));
        }

        local_scopes_ = std::move(saved_scopes);
        decrement_active_template(tmpl_key);

        generated_structs_.push_back(std::move(specialized));
        return mangled_name;
    }

    std::string instantiate_func(const ResolvedGenericFunc& resolved,
                                 const std::vector<TelosType>& concrete_args,
                                 const std::string& path,
                                 uint32_t mono_depth) {
        if (!diags_.empty()) {
            return kPoisonName;
        }
        const std::string display = resolved.owner_module + "::" + resolved.decl->id;
        const std::string tmpl_key = "fn:" + display;
        const auto mangled = mangle_specialization(
            'F', resolved.owner_module, resolved.decl->id, concrete_args, display, tmpl_key, path);
        if (!mangled.has_value()) {
            return kPoisonName;
        }
        const std::string& mangled_name = *mangled;
        const std::string mangled_id = "fn:" + mangled_name;
        if (const auto it = func_cache_.find(mangled_id); it != func_cache_.end()) {
            return it->second;
        }

        if (!check_mono_limits("function", display, tmpl_key, path, mono_depth)) {
            return kPoisonName;
        }

        if (existing_fn_ids_.contains(mangled_id) ||
            existing_extern_ids_.contains(mangled_id) ||
            existing_global_ids_.contains(mangled_id) ||
            generated_fn_ids_.contains(mangled_id) ||
            existing_fn_names_.contains(mangled_name) ||
            generated_fn_names_.contains(mangled_name)) {
            diags_.push_back(make_diag(
                ErrorCode::DuplicateDefinition,
                "MonomorphizationNameCollision",
                path,
                "Monomorphized function '" + mangled_name + "' (id '" + mangled_id +
                    "') collides with an existing declaration",
                "distinct function symbol",
                mangled_id));
            return kPoisonName;
        }

        ++total_instantiations_;
        generated_fn_ids_.insert(mangled_id);
        generated_fn_names_.insert(mangled_name);
        // Register in cache BEFORE recursing so monomorphic recursive generic functions terminate!
        func_cache_.emplace(mangled_id, mangled_id);

        SubstMap subst;
        subst.reserve(resolved.decl->type_params.size());
        for (size_t i = 0; i < resolved.decl->type_params.size(); ++i) {
            subst.emplace(resolved.decl->type_params[i], concrete_args[i]);
        }

        const TemplateContext child_ctx = make_child_ctx(
            resolved.is_local, resolved.owner_module, resolved.decl->id, resolved.owner_import_aliases);

        ++active_template_counts_[tmpl_key];

        // Fresh lexical binder scopes for this template body (params + `result`).
        auto saved_scopes = std::move(local_scopes_);
        local_scopes_.clear();
        if (!child_ctx.is_local) {
            local_scopes_.emplace_back();
            for (const auto& p : resolved.decl->params) {
                local_scopes_.back().insert(p.name);
            }
            local_scopes_.back().insert("result");
        }

        FuncDecl specialized;
        specialized.id = mangled_id;
        specialized.name = mangled_name;
        specialized.export_c = false;
        specialized.constant_time = resolved.decl->constant_time;
        specialized.visibility = Visibility::Private;
        specialized.visibility_explicit = false;
        specialized.effects = resolved.decl->effects;
        specialized.origin = resolved.decl->origin;
        specialized.taint_role = resolved.decl->taint_role;
        specialized.typestate_op = resolved.decl->typestate_op;

        specialized.params.reserve(resolved.decl->params.size());
        for (size_t i = 0; i < resolved.decl->params.size(); ++i) {
            ParamDecl p;
            p.name = resolved.decl->params[i].name;
            p.type = substitute_type(
                resolved.decl->params[i].type, subst, child_ctx,
                path + ".param(" + p.name + ")", 0, mono_depth + 1);
            p.secret = resolved.decl->params[i].secret;
            specialized.params.push_back(std::move(p));
        }

        specialized.ret_type = substitute_type(
            resolved.decl->ret_type, subst, child_ctx, path + ".ret_type", 0, mono_depth + 1);

        specialized.requires_exprs.reserve(resolved.decl->requires_exprs.size());
        for (size_t i = 0; i < resolved.decl->requires_exprs.size(); ++i) {
            specialized.requires_exprs.push_back(substitute_expr(
                resolved.decl->requires_exprs[i], subst, child_ctx,
                path + ".requires[" + std::to_string(i) + "]", 0, mono_depth + 1));
        }

        specialized.ensures_exprs.reserve(resolved.decl->ensures_exprs.size());
        for (size_t i = 0; i < resolved.decl->ensures_exprs.size(); ++i) {
            specialized.ensures_exprs.push_back(substitute_expr(
                resolved.decl->ensures_exprs[i], subst, child_ctx,
                path + ".ensures[" + std::to_string(i) + "]", 0, mono_depth + 1));
        }

        if (resolved.decl->decreases_expr.has_value()) {
            specialized.decreases_expr = substitute_expr(
                *resolved.decl->decreases_expr, subst, child_ctx,
                path + ".decreases", 0, mono_depth + 1);
        }

        specialized.body = substitute_stmts(
            resolved.decl->body, subst, child_ctx, path + ".body", 0, mono_depth + 1);

        local_scopes_ = std::move(saved_scopes);
        decrement_active_template(tmpl_key);

        generated_funcs_.push_back(std::move(specialized));
        return mangled_id;
    }

    TelosType substitute_type(const TelosType& t,
                              const SubstMap& subst,
                              const TemplateContext& ctx,
                              const std::string& path,
                              uint32_t type_depth,
                              uint32_t mono_depth) {
        if (type_depth > kMaxTypeDepth) {
            const bool has_active = !active_template_counts_.empty();
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                has_active ? "MonomorphizationCycle" : "DepthLimitExceeded",
                path,
                "Substituted type nesting depth exceeds kMaxTypeDepth (" +
                    std::to_string(kMaxTypeDepth) + ")",
                "<= " + std::to_string(kMaxTypeDepth),
                std::to_string(type_depth)));
            return TelosType{TypeKind::Void};
        }
        switch (t.kind) {
            case TypeKind::TypeParam: {
                const auto it = subst.find(t.name);
                if (it == subst.end()) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "UnknownTypeParam",
                        path,
                        "Unbound type parameter '" + t.name + "' during monomorphization",
                        "bound type parameter",
                        t.name));
                    return TelosType{TypeKind::Void};
                }
                // Track the REAL depth of the resulting type (insertion point + bound type depth).
                const uint32_t total_depth = type_depth + type_depth_of(it->second);
                if (total_depth > kMaxTypeDepth) {
                    diags_.push_back(make_diag(
                        ErrorCode::DepthLimitExceeded,
                        "MonomorphizationDepthExceeded",
                        path,
                        "Substituting type parameter '" + t.name +
                            "' yields a type nested deeper than kMaxTypeDepth (" +
                            std::to_string(kMaxTypeDepth) + ")",
                        "<= " + std::to_string(kMaxTypeDepth),
                        std::to_string(total_depth)));
                    return TelosType{TypeKind::Void};
                }
                if (count_type_nodes(it->second, kMaxMonomorphTypeNodes) > kMaxMonomorphTypeNodes) {
                    diags_.push_back(make_diag(
                        ErrorCode::DomainValidationFailed,
                        "MonomorphizationLimitExceeded",
                        path,
                        "Type bound to type parameter '" + t.name + "' exceeds " +
                            std::to_string(kMaxMonomorphTypeNodes) + " type nodes",
                        "<= " + std::to_string(kMaxMonomorphTypeNodes),
                        "> " + std::to_string(kMaxMonomorphTypeNodes)));
                    return TelosType{TypeKind::Void};
                }
                return it->second;
            }
            case TypeKind::TypeApp: {
                const auto resolved = resolve_generic_struct(t.name, ctx);
                if (!resolved.has_value()) {
                    diags_.push_back(make_diag(
                        ErrorCode::UnknownOp,
                        "UnknownGenericStruct",
                        path,
                        "Unknown generic struct '" + t.name + "'",
                        "declared generic struct",
                        t.name));
                    return TelosType{TypeKind::Void};
                }
                if (resolved->foreign_private) {
                    push_foreign_private_template_diag(ctx, t.name, resolved->owner_module, path);
                    return TelosType{TypeKind::Void};
                }
                if (t.type_args.size() != resolved->decl->type_params.size()) {
                    diags_.push_back(make_diag(
                        ErrorCode::ArityMismatch,
                        "TypeArgCountMismatch",
                        path,
                        "Generic struct '" + t.name + "' expects " +
                            std::to_string(resolved->decl->type_params.size()) +
                            " type argument(s), got " + std::to_string(t.type_args.size()),
                        std::to_string(resolved->decl->type_params.size()),
                        std::to_string(t.type_args.size())));
                    return TelosType{TypeKind::Void};
                }
                std::vector<TelosType> concrete_args;
                concrete_args.reserve(t.type_args.size());
                for (size_t i = 0; i < t.type_args.size(); ++i) {
                    concrete_args.push_back(substitute_type(
                        t.type_args[i], subst, ctx,
                        path + ".type_args[" + std::to_string(i) + "]",
                        type_depth + 1, mono_depth));
                }
                if (!diags_.empty()) {
                    return TelosType{TypeKind::Void};
                }
                const std::string mangled =
                    instantiate_struct(*resolved, concrete_args, path, mono_depth);
                return TelosType::make_struct(mangled);
            }
            case TypeKind::Struct:
            case TypeKind::Enum: {
                TelosType out = t;
                out.name = resolve_in_owner(t.name, OwnerSymKind::Type, ctx, path);
                return out;
            }
            case TypeKind::Result: {
                TelosType ok_t = t.elem ? substitute_type(*t.elem, subst, ctx, path + ".ok",
                                                          type_depth + 1, mono_depth)
                                        : TelosType{TypeKind::Void};
                TelosType err_t = t.err_type ? substitute_type(*t.err_type, subst, ctx, path + ".err",
                                                               type_depth + 1, mono_depth)
                                             : TelosType{TypeKind::Void};
                return TelosType::make_result(std::move(ok_t), std::move(err_t));
            }
            case TypeKind::Slice:
            case TypeKind::MutSlice:
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::StackBuf:
            case TypeKind::Mutex:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Vec: {
                TelosType out = t;
                if (out.elem) {
                    out.elem = std::make_unique<TelosType>(substitute_type(
                        *out.elem, subst, ctx, path + ".elem", type_depth + 1, mono_depth));
                }
                return out;
            }
            case TypeKind::FnPtr: {
                TelosType out = t;
                for (size_t i = 0; i < out.fn_params.size(); ++i) {
                    out.fn_params[i] = substitute_type(
                        out.fn_params[i], subst, ctx, path + ".params[" + std::to_string(i) + "]",
                        type_depth + 1, mono_depth);
                }
                if (out.elem) {
                    out.elem = std::make_unique<TelosType>(substitute_type(
                        *out.elem, subst, ctx, path + ".ret", type_depth + 1, mono_depth));
                }
                return out;
            }
            default:
                return t;
        }
    }

    Expr substitute_expr(const Expr& expr,
                         const SubstMap& subst,
                         const TemplateContext& ctx,
                         const std::string& path,
                         uint32_t expr_depth,
                         uint32_t mono_depth) {
        if (expr_depth > kMaxIrDepth) {
            push_ir_depth_diag(path, expr_depth);
            return expr.clone();
        }
        return std::visit(
            [&](const auto& node) -> Expr {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::Call>) {
                    std::vector<Expr> new_args;
                    new_args.reserve(node.args.size());
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        new_args.push_back(substitute_expr(
                            node.args[i], subst, ctx,
                            path + ".args[" + std::to_string(i) + "]",
                            expr_depth + 1, mono_depth));
                    }
                    const auto resolved = resolve_generic_func(node.callee_id, ctx);
                    if (resolved.has_value()) {
                        if (resolved->foreign_private) {
                            push_foreign_private_template_diag(
                                ctx, node.callee_id, resolved->owner_module, path + ".callee_id");
                            return Expr::make_call(node.callee_id, std::move(new_args));
                        }
                        if (node.type_args.size() != resolved->decl->type_params.size()) {
                            diags_.push_back(make_diag(
                                ErrorCode::ArityMismatch,
                                "TypeArgCountMismatch",
                                path + ".type_args",
                                "Generic function '" + node.callee_id + "' expects " +
                                    std::to_string(resolved->decl->type_params.size()) +
                                    " type argument(s), got " +
                                    std::to_string(node.type_args.size()),
                                std::to_string(resolved->decl->type_params.size()),
                                std::to_string(node.type_args.size())));
                            return Expr::make_call(node.callee_id, std::move(new_args));
                        }
                        std::vector<TelosType> concrete_args;
                        concrete_args.reserve(node.type_args.size());
                        for (size_t i = 0; i < node.type_args.size(); ++i) {
                            concrete_args.push_back(substitute_type(
                                node.type_args[i], subst, ctx,
                                path + ".type_args[" + std::to_string(i) + "]",
                                0, mono_depth));
                        }
                        if (!diags_.empty()) {
                            return Expr::make_call(node.callee_id, std::move(new_args));
                        }
                        std::string mangled_callee =
                            instantiate_func(*resolved, concrete_args, path, mono_depth);
                        return Expr::make_call(std::move(mangled_callee), std::move(new_args));
                    }
                    if (!node.type_args.empty()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch,
                            "TypeArgCountMismatch",
                            path + ".type_args",
                            "Function '" + node.callee_id +
                                "' is not a generic function and accepts 0 type arguments",
                            "0",
                            std::to_string(node.type_args.size())));
                    }
                    std::string rewritten_callee = resolve_in_owner(
                        node.callee_id, OwnerSymKind::Func, ctx, path + ".callee_id");
                    return Expr::make_call(std::move(rewritten_callee), std::move(new_args));
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    std::vector<Expr> new_vals;
                    new_vals.reserve(node.field_values.size());
                    for (size_t i = 0; i < node.field_values.size(); ++i) {
                        new_vals.push_back(substitute_expr(
                            node.field_values[i], subst, ctx,
                            path + ".field_values[" + std::to_string(i) + "]",
                            expr_depth + 1, mono_depth));
                    }
                    const auto resolved = resolve_generic_struct(node.type_name, ctx);
                    if (resolved.has_value()) {
                        if (resolved->foreign_private) {
                            push_foreign_private_template_diag(
                                ctx, node.type_name, resolved->owner_module, path + ".type_name");
                            return Expr::make_struct_init(node.type_name, std::move(new_vals));
                        }
                        if (node.type_args.size() != resolved->decl->type_params.size()) {
                            diags_.push_back(make_diag(
                                ErrorCode::ArityMismatch,
                                "TypeArgCountMismatch",
                                path + ".type_args",
                                "Generic struct '" + node.type_name + "' expects " +
                                    std::to_string(resolved->decl->type_params.size()) +
                                    " type argument(s), got " +
                                    std::to_string(node.type_args.size()),
                                std::to_string(resolved->decl->type_params.size()),
                                std::to_string(node.type_args.size())));
                            return Expr::make_struct_init(node.type_name, std::move(new_vals));
                        }
                        std::vector<TelosType> concrete_args;
                        concrete_args.reserve(node.type_args.size());
                        for (size_t i = 0; i < node.type_args.size(); ++i) {
                            concrete_args.push_back(substitute_type(
                                node.type_args[i], subst, ctx,
                                path + ".type_args[" + std::to_string(i) + "]",
                                0, mono_depth));
                        }
                        if (!diags_.empty()) {
                            return Expr::make_struct_init(node.type_name, std::move(new_vals));
                        }
                        std::string mangled_struct =
                            instantiate_struct(*resolved, concrete_args, path, mono_depth);
                        return Expr::make_struct_init(std::move(mangled_struct), std::move(new_vals));
                    }
                    if (!node.type_args.empty()) {
                        diags_.push_back(make_diag(
                            ErrorCode::ArityMismatch,
                            "TypeArgCountMismatch",
                            path + ".type_args",
                            "Struct '" + node.type_name +
                                "' is not a generic struct and accepts 0 type arguments",
                            "0",
                            std::to_string(node.type_args.size())));
                    }
                    std::string rewritten_type = resolve_in_owner(
                        node.type_name, OwnerSymKind::Type, ctx, path + ".type_name");
                    return Expr::make_struct_init(std::move(rewritten_type), std::move(new_vals));
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    std::string rewritten_enum = resolve_in_owner(
                        node.enum_name, OwnerSymKind::Type, ctx, path + ".enum_name");
                    std::optional<Expr> new_payload;
                    if (node.payload) {
                        new_payload = substitute_expr(
                            *node.payload, subst, ctx, path + ".payload", expr_depth + 1, mono_depth);
                    }
                    return Expr::make_enum_init(
                        std::move(rewritten_enum), node.variant_name, std::move(new_payload));
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    return Expr::make_unary(
                        node.op,
                        node.operand ? substitute_expr(*node.operand, subst, ctx, path + ".operand",
                                                       expr_depth + 1, mono_depth)
                                     : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    return Expr::make_binary(
                        node.op,
                        node.lhs ? substitute_expr(*node.lhs, subst, ctx, path + ".lhs",
                                                   expr_depth + 1, mono_depth)
                                 : Expr::make_i32(0),
                        node.rhs ? substitute_expr(*node.rhs, subst, ctx, path + ".rhs",
                                                   expr_depth + 1, mono_depth)
                                 : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    return Expr::make_field_get(
                        node.base ? substitute_expr(*node.base, subst, ctx, path + ".base",
                                                    expr_depth + 1, mono_depth)
                                  : Expr::make_i32(0),
                        node.field_name);
                } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                    TelosType ok_t = substitute_type(node.ok_type, subst, ctx, path + ".ok_type", 0, mono_depth);
                    TelosType err_t = substitute_type(node.err_type, subst, ctx, path + ".err_type", 0, mono_depth);
                    Expr val = node.value ? substitute_expr(*node.value, subst, ctx, path + ".value",
                                                            expr_depth + 1, mono_depth)
                                          : Expr::make_i32(0);
                    return Expr::make_ok(std::move(ok_t), std::move(err_t), std::move(val));
                } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                    TelosType ok_t = substitute_type(node.ok_type, subst, ctx, path + ".ok_type", 0, mono_depth);
                    TelosType err_t = substitute_type(node.err_type, subst, ctx, path + ".err_type", 0, mono_depth);
                    Expr val = node.value ? substitute_expr(*node.value, subst, ctx, path + ".value",
                                                            expr_depth + 1, mono_depth)
                                          : Expr::make_i32(0);
                    return Expr::make_err(std::move(ok_t), std::move(err_t), std::move(val));
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    return Expr::make_slice_len(
                        node.slice ? substitute_expr(*node.slice, subst, ctx, path + ".slice",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    return Expr::make_slice_index(
                        node.slice ? substitute_expr(*node.slice, subst, ctx, path + ".slice",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i32(0),
                        node.index ? substitute_expr(*node.index, subst, ctx, path + ".index",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                    return Expr::make_slice_load_le(
                        substitute_type(node.target_type, subst, ctx, path + ".target_type", 0, mono_depth),
                        node.slice ? substitute_expr(*node.slice, subst, ctx, path + ".slice",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i32(0),
                        node.offset ? substitute_expr(*node.offset, subst, ctx, path + ".offset",
                                                      expr_depth + 1, mono_depth)
                                    : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                    return Expr::make_subslice(
                        node.slice ? substitute_expr(*node.slice, subst, ctx, path + ".slice",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i32(0),
                        node.start ? substitute_expr(*node.start, subst, ctx, path + ".start",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i64(0),
                        node.len ? substitute_expr(*node.len, subst, ctx, path + ".len",
                                                   expr_depth + 1, mono_depth)
                                 : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    return Expr::make_deref(
                        node.operand ? substitute_expr(*node.operand, subst, ctx, path + ".operand",
                                                       expr_depth + 1, mono_depth)
                                     : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                    TelosType tt = substitute_type(node.target_type, subst, ctx, path + ".target_type", 0, mono_depth);
                    Expr op = node.operand ? substitute_expr(*node.operand, subst, ctx, path + ".operand",
                                                             expr_depth + 1, mono_depth)
                                           : Expr::make_i32(0);
                    return Expr::make_cast(std::move(tt), std::move(op));
                } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                    TelosType tt = substitute_type(node.target_type, subst, ctx, path + ".target_type", 0, mono_depth);
                    Expr op = node.operand ? substitute_expr(*node.operand, subst, ctx, path + ".operand",
                                                             expr_depth + 1, mono_depth)
                                           : Expr::make_i32(0);
                    return Expr::make_bitcast(std::move(tt), std::move(op));
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    TelosType et = substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth);
                    Expr val = node.value ? substitute_expr(*node.value, subst, ctx, path + ".value",
                                                            expr_depth + 1, mono_depth)
                                          : Expr::make_i32(0);
                    return Expr::make_box_new(std::move(et), std::move(val));
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    TelosType et = substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth);
                    Expr len = node.len ? substitute_expr(*node.len, subst, ctx, path + ".len",
                                                          expr_depth + 1, mono_depth)
                                        : Expr::make_i64(0);
                    return Expr::make_buf_alloc(std::move(et), std::move(len), node.align_bytes);
                } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                    TelosType et = substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth);
                    return Expr::make_stack_buf_zero(std::move(et), node.len);
                } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                    Expr cap = node.cap ? substitute_expr(*node.cap, subst, ctx, path + ".cap",
                                                          expr_depth + 1, mono_depth)
                                        : Expr::make_i64(0);
                    return Expr::make_arena_create(std::move(cap), node.align_bytes);
                } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                    TelosType et = substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth);
                    Expr len = node.len ? substitute_expr(*node.len, subst, ctx, path + ".len",
                                                          expr_depth + 1, mono_depth)
                                        : Expr::make_i64(0);
                    return Expr::make_arena_alloc(node.var_name, std::move(et), std::move(len), node.align_bytes);
                } else if constexpr (std::is_same_v<T, Expr::ArenaUsed>) {
                    return Expr::make_arena_used(
                        node.arena ? substitute_expr(*node.arena, subst, ctx, path + ".arena",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::ArenaCap>) {
                    return Expr::make_arena_cap(
                        node.arena ? substitute_expr(*node.arena, subst, ctx, path + ".arena",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    return Expr::make_buf_len(
                        node.buf ? substitute_expr(*node.buf, subst, ctx, path + ".buf",
                                                   expr_depth + 1, mono_depth)
                                 : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                    TelosType et = substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth);
                    Expr init = node.init ? substitute_expr(*node.init, subst, ctx, path + ".init",
                                                            expr_depth + 1, mono_depth)
                                          : Expr::make_i32(0);
                    return Expr::make_mutex_new(std::move(et), std::move(init));
                } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                    TelosType et = substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth);
                    Expr init = node.init ? substitute_expr(*node.init, subst, ctx, path + ".init",
                                                            expr_depth + 1, mono_depth)
                                          : Expr::make_i32(0);
                    return Expr::make_atomic_new(std::move(et), std::move(init));
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    return Expr::make_atomic_load(
                        node.target ? substitute_expr(*node.target, subst, ctx, path + ".target",
                                                      expr_depth + 1, mono_depth)
                                    : Expr::make_i32(0),
                        node.order);
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    return Expr::make_atomic_fetch_add(
                        node.target ? substitute_expr(*node.target, subst, ctx, path + ".target",
                                                      expr_depth + 1, mono_depth)
                                    : Expr::make_i32(0),
                        node.delta ? substitute_expr(*node.delta, subst, ctx, path + ".delta",
                                                     expr_depth + 1, mono_depth)
                                   : Expr::make_i32(0),
                        node.order);
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    return Expr::make_atomic_cas(
                        node.target ? substitute_expr(*node.target, subst, ctx, path + ".target",
                                                      expr_depth + 1, mono_depth)
                                    : Expr::make_i32(0),
                        node.expected ? substitute_expr(*node.expected, subst, ctx, path + ".expected",
                                                        expr_depth + 1, mono_depth)
                                      : Expr::make_i32(0),
                        node.desired ? substitute_expr(*node.desired, subst, ctx, path + ".desired",
                                                       expr_depth + 1, mono_depth)
                                     : Expr::make_i32(0),
                        node.success_order,
                        node.failure_order);
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    std::vector<Expr> new_args;
                    new_args.reserve(node.args.size());
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        new_args.push_back(substitute_expr(
                            node.args[i], subst, ctx,
                            path + ".args[" + std::to_string(i) + "]",
                            expr_depth + 1, mono_depth));
                    }
                    if (!ctx.is_local && resolve_generic_func(node.callee_id, ctx).has_value()) {
                        diags_.push_back(make_diag(
                            ErrorCode::DomainValidationFailed,
                            "GenericSpawnTarget",
                            path + ".callee_id",
                            "Cannot spawn generic function '" + node.callee_id +
                                "' directly; wrap a concrete instantiation in a non-generic function",
                            "non-generic function",
                            node.callee_id));
                        return Expr::make_spawn(node.callee_id, std::move(new_args));
                    }
                    std::string rewritten_callee = resolve_in_owner(
                        node.callee_id, OwnerSymKind::Func, ctx, path + ".callee_id");
                    return Expr::make_spawn(std::move(rewritten_callee), std::move(new_args));
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    return Expr::make_var(resolve_var_name(node.name, ctx, path + ".name"));
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BorrowMut> ||
                                     std::is_same_v<T, Expr::BufAsSlice> ||
                                     std::is_same_v<T, Expr::BufAsMutSlice>) {
                    T copy = node;
                    copy.var_name = resolve_var_name(node.var_name, ctx, path + ".var_name");
                    return Expr(std::move(copy));
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    T copy = node;
                    copy.handle_var = resolve_var_name(node.handle_var, ctx, path + ".handle_var");
                    return Expr(std::move(copy));
                } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                    return Expr::make_fn_addr(
                        resolve_in_owner(node.callee_id, OwnerSymKind::Func, ctx, path + ".callee_id"));
                } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                    return Expr::make_fn_ptr_null(
                        substitute_type(node.fn_ptr_type, subst, ctx, path + ".fn_ptr_type", 0, mono_depth));
                } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                    return Expr::make_fn_ptr_is_null(
                        node.operand ? substitute_expr(*node.operand, subst, ctx, path + ".operand", expr_depth + 1, mono_depth)
                                     : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                    Expr callee = node.callee ? substitute_expr(*node.callee, subst, ctx, path + ".callee", expr_depth + 1, mono_depth)
                                              : Expr::make_i32(0);
                    std::vector<Expr> new_args;
                    new_args.reserve(node.args.size());
                    for (size_t i = 0; i < node.args.size(); ++i) {
                        new_args.push_back(substitute_expr(
                            node.args[i], subst, ctx, path + ".args[" + std::to_string(i) + "]",
                            expr_depth + 1, mono_depth));
                    }
                    return Expr::make_call_indirect(std::move(callee), std::move(new_args));
                } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                    return Expr::make_condvar_wait_timeout(
                        node.condvar ? substitute_expr(*node.condvar, subst, ctx, path + ".condvar", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.mutex ? substitute_expr(*node.mutex, subst, ctx, path + ".mutex", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.timeout_ns ? substitute_expr(*node.timeout_ns, subst, ctx, path + ".timeout_ns", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                    TelosType et = substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth);
                    Expr init = node.init ? substitute_expr(*node.init, subst, ctx, path + ".init", expr_depth + 1, mono_depth)
                                          : Expr::make_i32(0);
                    return Expr::make_rwlock_new(std::move(et), std::move(init));
                } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                    TelosType et = substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth);
                    Expr val = node.value ? substitute_expr(*node.value, subst, ctx, path + ".value", expr_depth + 1, mono_depth)
                                          : Expr::make_i32(0);
                    return Expr::make_arc_new(std::move(et), std::move(val));
                } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                    return Expr::make_arc_clone(
                        node.arc ? substitute_expr(*node.arc, subst, ctx, path + ".arc", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                    return Expr::make_arc_deref(
                        node.arc ? substitute_expr(*node.arc, subst, ctx, path + ".arc", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                    return Expr::make_arc_strong_count(
                        node.arc ? substitute_expr(*node.arc, subst, ctx, path + ".arc", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                    return Expr::make_vec_new(substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth));
                } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                    return Expr::make_vec_len(node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::VecCap>) {
                    return Expr::make_vec_cap(node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                    return Expr::make_vec_push(
                        node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.value ? substitute_expr(*node.value, subst, ctx, path + ".value", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::VecPop>) {
                    return Expr::make_vec_pop(node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::VecGet>) {
                    return Expr::make_vec_get(
                        node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.index ? substitute_expr(*node.index, subst, ctx, path + ".index", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::VecBorrow>) {
                    return Expr::make_vec_borrow(
                        node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.index ? substitute_expr(*node.index, subst, ctx, path + ".index", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::VecBorrowMut>) {
                    return Expr::make_vec_borrow_mut(
                        node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.index ? substitute_expr(*node.index, subst, ctx, path + ".index", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::VecRemove>) {
                    return Expr::make_vec_remove(
                        node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.index ? substitute_expr(*node.index, subst, ctx, path + ".index", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::VecAsSlice>) {
                    return Expr::make_vec_as_slice(node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::VecAsMutSlice>) {
                    return Expr::make_vec_as_mut_slice(node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                    return Expr::make_arc_new_with_drop(
                        substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth),
                        node.value ? substitute_expr(*node.value, subst, ctx, path + ".value", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.drop_fn ? substitute_expr(*node.drop_fn, subst, ctx, path + ".drop_fn", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                    return Expr::make_arc_into_raw(
                        node.arc ? substitute_expr(*node.arc, subst, ctx, path + ".arc", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.tag);
                } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw>) {
                    return Expr::make_arc_from_raw(
                        substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth),
                        node.raw ? substitute_expr(*node.raw, subst, ctx, path + ".raw", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                    return Expr::make_arc_borrow_raw(
                        substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth),
                        node.raw ? substitute_expr(*node.raw, subst, ctx, path + ".raw", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::ArcCloneRaw>) {
                    return Expr::make_arc_clone_raw(
                        substitute_type(node.elem_type, subst, ctx, path + ".elem_type", 0, mono_depth),
                        node.raw ? substitute_expr(*node.raw, subst, ctx, path + ".raw", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                    return Expr::make_atomic_fetch_sub(
                        node.target ? substitute_expr(*node.target, subst, ctx, path + ".target", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.delta ? substitute_expr(*node.delta, subst, ctx, path + ".delta", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.order);
                } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                    return Expr::make_atomic_swap(
                        node.target ? substitute_expr(*node.target, subst, ctx, path + ".target", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.value ? substitute_expr(*node.value, subst, ctx, path + ".value", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.order);
                } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                    return Expr::make_handle_is_null(
                        node.operand ? substitute_expr(*node.operand, subst, ctx, path + ".operand", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice>) {
                    return Expr::make_raw_ptr_as_slice(
                        node.ptr ? substitute_expr(*node.ptr, subst, ctx, path + ".ptr", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.len ? substitute_expr(*node.len, subst, ctx, path + ".len", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                    return Expr::make_raw_ptr_as_mut_slice(
                        node.ptr ? substitute_expr(*node.ptr, subst, ctx, path + ".ptr", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.len ? substitute_expr(*node.len, subst, ctx, path + ".len", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                    return Expr::make_slice_as_raw_ptr(
                        node.slice ? substitute_expr(*node.slice, subst, ctx, path + ".slice", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                    return Expr::make_aligned_alloc_bytes(
                        node.align ? substitute_expr(*node.align, subst, ctx, path + ".align", expr_depth + 1, mono_depth) : Expr::make_u64(8),
                        node.size ? substitute_expr(*node.size, subst, ctx, path + ".size", expr_depth + 1, mono_depth) : Expr::make_u64(1));
                } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                    return Expr::make_strz_as_slice(
                        node.operand ? substitute_expr(*node.operand, subst, ctx, path + ".operand", expr_depth + 1, mono_depth) : Expr::make_str_z(""));
                } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                    return Expr::make_slice_cmp(
                        node.a ? substitute_expr(*node.a, subst, ctx, path + ".a", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.b ? substitute_expr(*node.b, subst, ctx, path + ".b", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                    return Expr::make_slice_eq(
                        node.a ? substitute_expr(*node.a, subst, ctx, path + ".a", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.b ? substitute_expr(*node.b, subst, ctx, path + ".b", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                    return Expr::make_slice_find_byte(
                        node.slice ? substitute_expr(*node.slice, subst, ctx, path + ".slice", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.needle ? substitute_expr(*node.needle, subst, ctx, path + ".needle", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                    return Expr::make_vec_reserve(
                        node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.additional ? substitute_expr(*node.additional, subst, ctx, path + ".additional", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                    return Expr::make_vec_extend_slice(
                        node.vec ? substitute_expr(*node.vec, subst, ctx, path + ".vec", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.src ? substitute_expr(*node.src, subst, ctx, path + ".src", expr_depth + 1, mono_depth) : Expr::make_i32(0));
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                    return Expr::make_slice_load_be(
                        substitute_type(node.target_type, subst, ctx, path + ".target_type", 0, mono_depth),
                        node.slice ? substitute_expr(*node.slice, subst, ctx, path + ".slice", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.offset ? substitute_expr(*node.offset, subst, ctx, path + ".offset", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                    return Expr::make_slice_load_u16(
                        node.big_endian,
                        node.slice ? substitute_expr(*node.slice, subst, ctx, path + ".slice", expr_depth + 1, mono_depth) : Expr::make_i32(0),
                        node.offset ? substitute_expr(*node.offset, subst, ctx, path + ".offset", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                    return Expr::make_var_addr_mut(resolve_var_name(node.var_name, ctx, path + ".var_name"));
                } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                    return Expr::make_raw_ptr_offset(
                        node.ptr ? substitute_expr(*node.ptr, subst, ctx, path + ".ptr", expr_depth + 1, mono_depth) : Expr::make_handle_null("RawBuf"),
                        node.byte_offset ? substitute_expr(*node.byte_offset, subst, ctx, path + ".byte_offset", expr_depth + 1, mono_depth) : Expr::make_i64(0));
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                    return Expr::make_raw_ptr_load_ptr(
                        node.ptr ? substitute_expr(*node.ptr, subst, ctx, path + ".ptr", expr_depth + 1, mono_depth) : Expr::make_handle_null("RawBuf"));
                } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                    return Expr::make_raw_ptr_load_scalar(
                        substitute_type(node.value_type, subst, ctx, path + ".value_type", 0, mono_depth),
                        node.ptr ? substitute_expr(*node.ptr, subst, ctx, path + ".ptr", expr_depth + 1, mono_depth) : Expr::make_handle_null("RawBuf"));
                } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                    return Expr::make_sizeof_type(
                        substitute_type(node.target_type, subst, ctx, path + ".target_type", 0, mono_depth));
                } else {
                    return Expr(node);
                }
            },
            expr.node);
    }

    std::vector<Stmt> substitute_stmts(const std::vector<Stmt>& stmts,
                                       const SubstMap& subst,
                                       const TemplateContext& ctx,
                                       const std::string& path,
                                       uint32_t stmt_depth,
                                       uint32_t mono_depth) {
        if (stmt_depth > kMaxIrDepth) {
            push_ir_depth_diag(path, stmt_depth);
            return stmts;
        }
        std::vector<Stmt> out;
        out.reserve(stmts.size());
        // Lexical block scope for local binders (only tracked inside imported templates).
        LocalScopeGuard scope_guard(local_scopes_, !ctx.is_local);
        for (size_t i = 0; i < stmts.size(); ++i) {
            const std::string spath = path + "[" + std::to_string(i) + "]";
            out.push_back(std::visit(
                [&](const auto& node) -> Stmt {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        Stmt::Let copy;
                        copy.name = node.name;
                        copy.type = substitute_type(node.type, subst, ctx, spath + ".type", 0, mono_depth);
                        if (node.init.has_value()) {
                            copy.init = substitute_expr(
                                *node.init, subst, ctx, spath + ".init", 0, mono_depth);
                        }
                        scope_guard.bind(node.name);
                        return Stmt(std::move(copy));
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        return Stmt(Stmt::Assign{
                            resolve_var_name(node.name, ctx, spath + ".name"),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth),
                        });
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        Stmt::If copy;
                        copy.cond = substitute_expr(node.cond, subst, ctx, spath + ".cond", 0, mono_depth);
                        copy.then_body = substitute_stmts(
                            node.then_body, subst, ctx, spath + ".then_body", stmt_depth + 1, mono_depth);
                        copy.else_body = substitute_stmts(
                            node.else_body, subst, ctx, spath + ".else_body", stmt_depth + 1, mono_depth);
                        return Stmt(std::move(copy));
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        Stmt::While copy;
                        copy.cond = substitute_expr(node.cond, subst, ctx, spath + ".cond", 0, mono_depth);
                        copy.invariants.reserve(node.invariants.size());
                        for (size_t j = 0; j < node.invariants.size(); ++j) {
                            copy.invariants.push_back(substitute_expr(
                                node.invariants[j], subst, ctx,
                                spath + ".invariants[" + std::to_string(j) + "]", 0, mono_depth));
                        }
                        if (node.decreases.has_value()) {
                            copy.decreases = substitute_expr(
                                *node.decreases, subst, ctx, spath + ".decreases", 0, mono_depth);
                        }
                        copy.body = substitute_stmts(
                            node.body, subst, ctx, spath + ".body", stmt_depth + 1, mono_depth);
                        return Stmt(std::move(copy));
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        Stmt::Return copy;
                        if (node.value.has_value()) {
                            copy.value = substitute_expr(
                                *node.value, subst, ctx, spath + ".value", 0, mono_depth);
                        }
                        return Stmt(std::move(copy));
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        return Stmt(Stmt::ExprStmt{
                            substitute_expr(node.expr, subst, ctx, spath + ".expr", 0, mono_depth),
                        });
                    } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                        return Stmt::make_field_set(
                            resolve_var_name(node.var_name, ctx, spath + ".var_name"),
                            node.field_name,
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                        return Stmt::make_deref_assign(
                            resolve_var_name(node.var_name, ctx, spath + ".var_name"),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        Stmt::Match copy;
                        copy.scrutinee = substitute_expr(
                            node.scrutinee, subst, ctx, spath + ".scrutinee", 0, mono_depth);
                        copy.arms.reserve(node.arms.size());
                        for (size_t j = 0; j < node.arms.size(); ++j) {
                            MatchArm arm;
                            arm.variant_name = node.arms[j].variant_name;
                            arm.bind_name = node.arms[j].bind_name;
                            LocalScopeGuard arm_scope(local_scopes_, !ctx.is_local);
                            if (arm.bind_name.has_value()) {
                                arm_scope.bind(*arm.bind_name);
                            }
                            arm.body = substitute_stmts(
                                node.arms[j].body, subst, ctx,
                                spath + ".arms[" + std::to_string(j) + "].body",
                                stmt_depth + 1, mono_depth);
                            copy.arms.push_back(std::move(arm));
                        }
                        return Stmt(std::move(copy));
                    } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                        return Stmt::make_slice_set(
                            resolve_var_name(node.var_name, ctx, spath + ".var_name"),
                            substitute_expr(node.index, subst, ctx, spath + ".index", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                        return Stmt::make_slice_store_le(
                            substitute_type(node.value_type, subst, ctx, spath + ".value_type", 0, mono_depth),
                            resolve_var_name(node.var_name, ctx, spath + ".var_name"),
                            substitute_expr(node.offset, subst, ctx, spath + ".offset", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                        return Stmt::make_slice_copy(
                            substitute_expr(node.dst, subst, ctx, spath + ".dst", 0, mono_depth),
                            substitute_expr(node.dst_ofs, subst, ctx, spath + ".dst_ofs", 0, mono_depth),
                            substitute_expr(node.src, subst, ctx, spath + ".src", 0, mono_depth),
                            substitute_expr(node.src_ofs, subst, ctx, spath + ".src_ofs", 0, mono_depth),
                            substitute_expr(node.len, subst, ctx, spath + ".len", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                        return Stmt::make_atomic_store(
                            substitute_expr(node.target, subst, ctx, spath + ".target", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth),
                            node.order);
                    } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                        return Stmt::make_arena_reset(node.var_name);
                    } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                        return Stmt::make_condvar_wait(
                            substitute_expr(node.condvar, subst, ctx, spath + ".condvar", 0, mono_depth),
                            substitute_expr(node.mutex, subst, ctx, spath + ".mutex", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                        return Stmt::make_condvar_notify(
                            substitute_expr(node.condvar, subst, ctx, spath + ".condvar", 0, mono_depth),
                            node.all);
                    } else if constexpr (std::is_same_v<T, Stmt::WithReadLock>) {
                        Expr rw_expr = substitute_expr(node.rwlock_expr, subst, ctx, spath + ".rwlock_expr", 0, mono_depth);
                        LocalScopeGuard guard_scope(local_scopes_, !ctx.is_local);
                        guard_scope.bind(node.guard_name);
                        return Stmt::make_with_read_lock(
                            std::move(rw_expr), node.guard_name,
                            substitute_stmts(node.body, subst, ctx, spath + ".body", stmt_depth + 1, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::WithWriteLock>) {
                        Expr rw_expr = substitute_expr(node.rwlock_expr, subst, ctx, spath + ".rwlock_expr", 0, mono_depth);
                        LocalScopeGuard guard_scope(local_scopes_, !ctx.is_local);
                        guard_scope.bind(node.guard_name);
                        return Stmt::make_with_write_lock(
                            std::move(rw_expr), node.guard_name,
                            substitute_stmts(node.body, subst, ctx, spath + ".body", stmt_depth + 1, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                        return Stmt::make_vec_set(
                            substitute_expr(node.vec, subst, ctx, spath + ".vec", 0, mono_depth),
                            substitute_expr(node.index, subst, ctx, spath + ".index", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                        return Stmt::make_vec_clear(
                            substitute_expr(node.vec, subst, ctx, spath + ".vec", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                        return Stmt::make_os_errno_set(
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                        return Stmt::make_thread_yield();
                    } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                        return Stmt::make_aligned_free_bytes(
                            substitute_expr(node.ptr, subst, ctx, spath + ".ptr", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                        return Stmt::make_slice_fill(
                            substitute_expr(node.dst, subst, ctx, spath + ".dst", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                        return Stmt::make_vec_truncate(
                            substitute_expr(node.vec, subst, ctx, spath + ".vec", 0, mono_depth),
                            substitute_expr(node.new_len, subst, ctx, spath + ".new_len", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe>) {
                        return Stmt::make_slice_store_be(
                            substitute_type(node.value_type, subst, ctx, spath + ".value_type", 0, mono_depth),
                            resolve_var_name(node.var_name, ctx, spath + ".var_name"),
                            substitute_expr(node.offset, subst, ctx, spath + ".offset", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::SliceStoreU16>) {
                        return Stmt::make_slice_store_u16(
                            node.big_endian,
                            resolve_var_name(node.var_name, ctx, spath + ".var_name"),
                            substitute_expr(node.offset, subst, ctx, spath + ".offset", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                        return Stmt::make_thread_sleep_ns(
                            substitute_expr(node.ns, subst, ctx, spath + ".ns", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr>) {
                        return Stmt::make_raw_ptr_store_ptr(
                            substitute_expr(node.ptr, subst, ctx, spath + ".ptr", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                        return Stmt::make_raw_ptr_store_scalar(
                            substitute_type(node.value_type, subst, ctx, spath + ".value_type", 0, mono_depth),
                            substitute_expr(node.ptr, subst, ctx, spath + ".ptr", 0, mono_depth),
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else {
                        // Stmt::WithLock
                        Expr mutex_expr = substitute_expr(
                            node.mutex_expr, subst, ctx, spath + ".mutex_expr", 0, mono_depth);
                        LocalScopeGuard guard_scope(local_scopes_, !ctx.is_local);
                        guard_scope.bind(node.guard_name);
                        return Stmt::make_with_lock(
                            std::move(mutex_expr),
                            node.guard_name,
                            substitute_stmts(
                                node.body, subst, ctx, spath + ".body", stmt_depth + 1, mono_depth));
                    }
                },
                stmts[i].node));
        }
        return out;
    }

    const TelosModule& mod_;
    const ImportedSymbolTable* imports_ = nullptr;
    TemplateContext root_ctx_;

    std::unordered_map<std::string, const StructDecl*> local_generic_structs_;
    std::unordered_map<std::string, const FuncDecl*> local_generic_funcs_;
    std::unordered_map<std::string, std::string> module_to_root_alias_;

    std::unordered_set<std::string> existing_struct_names_;
    std::unordered_set<std::string> existing_enum_names_;
    std::unordered_set<std::string> existing_global_ids_;
    std::unordered_set<std::string> existing_global_names_;
    std::unordered_set<std::string> existing_extern_ids_;
    std::unordered_set<std::string> existing_fn_ids_;
    std::unordered_set<std::string> existing_fn_names_;

    std::unordered_map<std::string, std::string> struct_cache_;
    std::unordered_map<std::string, std::string> func_cache_;
    std::unordered_set<std::string> generated_struct_names_;
    std::unordered_set<std::string> generated_fn_ids_;
    std::unordered_set<std::string> generated_fn_names_;
    bool is_active_cycle(const std::string& tmpl_key) const noexcept {
        if (const auto it = active_template_counts_.find(tmpl_key);
            it != active_template_counts_.end() && it->second > 0) {
            return true;
        }
        for (const auto& [_, cnt] : active_template_counts_) {
            if (cnt >= 2) {
                return true;
            }
        }
        return false;
    }

    void decrement_active_template(const std::string& tmpl_key) {
        if (auto it = active_template_counts_.find(tmpl_key); it != active_template_counts_.end()) {
            if (it->second <= 1) {
                active_template_counts_.erase(it);
            } else {
                --it->second;
            }
        }
    }

    std::unordered_map<std::string, size_t> active_template_counts_;
    // Lexical local-binder scopes of the imported template body currently being specialized.
    std::vector<std::unordered_set<std::string>> local_scopes_;
    size_t total_instantiations_ = 0;

    std::vector<StructDecl> generated_structs_;
    std::vector<FuncDecl> generated_funcs_;
    std::vector<RepairDiagnostic> diags_;
};

}  // namespace

MonomorphizeOutcome TelosMonomorphizer::monomorphize(const TelosModule& mod,
                                                     const ImportedSymbolTable* imports) {
    if (!uses_v6_features(mod) && !imports_have_generics(imports)) {
        MonomorphizeOutcome fast;
        fast.ok = true;
        fast.module = mod;
        return fast;
    }
    return MonomorphizerImpl(mod, imports).run();
}

}  // namespace telos
