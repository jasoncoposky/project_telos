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

std::string sanitize_ident_segment(std::string_view sv) {
    std::string out;
    out.reserve(sv.size());
    for (unsigned char c : sv) {
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
            (c >= '0' && c <= '9') || c == '_') {
            out.push_back(static_cast<char>(c));
        } else {
            char hex[8];
            std::snprintf(hex, sizeof(hex), "_x%02x_", static_cast<unsigned>(c));
            out.append(hex);
        }
    }
    return out;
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

// Strictly injective, prefix-free mangling of concrete TelosTypes into valid identifiers.
std::string mangle_concrete_type(const TelosType& t, uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return "void";
    }
    switch (t.kind) {
        case TypeKind::Void:         return "void";
        case TypeKind::Bool:         return "bool";
        case TypeKind::I32:          return "i32";
        case TypeKind::I64:          return "i64";
        case TypeKind::U8:           return "u8";
        case TypeKind::U32:          return "u32";
        case TypeKind::U64:          return "u64";
        case TypeKind::F32:          return "f32";
        case TypeKind::F64:          return "f64";
        case TypeKind::StrZ:         return "str_z";
        case TypeKind::Struct: {
            if (const auto q = split_qualified_name(t.name); q.has_value()) {
                const std::string sm = sanitize_ident_segment(q->alias);
                const std::string sl = sanitize_ident_segment(q->local);
                return "QS" + std::to_string(sm.size()) + "_" + sm + "_" +
                       std::to_string(sl.size()) + "_" + sl;
            }
            const std::string sn = sanitize_ident_segment(t.name);
            return "S" + std::to_string(sn.size()) + "_" + sn;
        }
        case TypeKind::Enum: {
            if (const auto q = split_qualified_name(t.name); q.has_value()) {
                const std::string sm = sanitize_ident_segment(q->alias);
                const std::string sl = sanitize_ident_segment(q->local);
                return "QE" + std::to_string(sm.size()) + "_" + sm + "_" +
                       std::to_string(sl.size()) + "_" + sl;
            }
            const std::string sn = sanitize_ident_segment(t.name);
            return "E" + std::to_string(sn.size()) + "_" + sn;
        }
        case TypeKind::Handle: {
            const std::string sn = sanitize_ident_segment(t.name);
            return "H" + std::to_string(sn.size()) + "_" + sn;
        }
        case TypeKind::Slice:
            return "Sl_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::MutSlice:
            return "MSl_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Box:
            return "Box_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Buf:
            return "Buf_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Mutex:
            return "Mtx_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Atomic:
            return "Atm_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::ThreadHandle:
            return "Thr_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Own:
            return "Own_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Ref:
            return "Ref_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::MutRef:
            return "MRef_" + (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Result:
            return "Res_" +
                   (t.elem ? mangle_concrete_type(*t.elem, depth + 1) : std::string("void")) + "_" +
                   (t.err_type ? mangle_concrete_type(*t.err_type, depth + 1) : std::string("void"));
        case TypeKind::TypeParam: {
            const std::string sn = sanitize_ident_segment(t.name);
            return "TP" + std::to_string(sn.size()) + "_" + sn;
        }
        case TypeKind::TypeApp: {
            const std::string sn = sanitize_ident_segment(t.name);
            std::string out = "TA" + std::to_string(sn.size()) + "_" + sn + "_" +
                              std::to_string(t.type_args.size());
            for (const auto& ta : t.type_args) {
                out.push_back('_');
                out.append(mangle_concrete_type(ta, depth + 1));
            }
            return out;
        }
    }
    return "void";
}

std::string mangle_type_arg_list(const std::vector<TelosType>& args) {
    std::string out;
    for (size_t i = 0; i < args.size(); ++i) {
        if (i > 0) {
            out.append("__");
        }
        out.append(mangle_concrete_type(args[i], 0));
    }
    return out;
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
    std::string alias_in_root;  // empty if local or transitive non-direct
    const std::unordered_map<std::string, std::string>* owner_import_aliases = nullptr;
};

struct ResolvedGenericStruct {
    bool is_local = true;
    std::string owner_module;
    std::string alias_in_root;
    const StructDecl* decl = nullptr;
    const std::unordered_map<std::string, std::string>* owner_import_aliases = nullptr;
};

struct ResolvedGenericFunc {
    bool is_local = true;
    std::string owner_module;
    std::string alias_in_root;
    const FuncDecl* decl = nullptr;
    const std::unordered_map<std::string, std::string>* owner_import_aliases = nullptr;
};

class MonomorphizerImpl {
public:
    MonomorphizerImpl(const TelosModule& mod, const ImportedSymbolTable* imports)
        : mod_(mod), imports_(imports) {
        root_ctx_.is_local = true;
        root_ctx_.owner_module = mod.module_name;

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
                module_to_root_alias_.emplace(view.module_name, alias);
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

    std::optional<ResolvedGenericStruct> resolve_generic_struct(
        std::string_view name,
        const TemplateContext& ctx) const {
        if (const auto q = split_qualified_name(name); q.has_value()) {
            if (imports_ == nullptr) {
                return std::nullopt;
            }
            if (ctx.is_local) {
                if (const auto* view = imports_->find_module_by_alias(q->alias); view != nullptr) {
                    if (const auto* gs = view->find_generic_struct(q->local); gs != nullptr) {
                        return ResolvedGenericStruct{
                            false, gs->owner_module, view->alias, &gs->decl, &gs->import_aliases};
                    }
                }
                return std::nullopt;
            }
            // Inside an imported template: map alias through owner_import_aliases -> canonical module
            std::string target_mod(q->alias);
            if (ctx.owner_import_aliases != nullptr) {
                if (const auto it = ctx.owner_import_aliases->find(std::string(q->alias));
                    it != ctx.owner_import_aliases->end()) {
                    target_mod = it->second;
                }
            }
            const std::string canon_key = target_mod + "::" + std::string(q->local);
            if (const auto it = imports_->canonical_generic_structs.find(canon_key);
                it != imports_->canonical_generic_structs.end()) {
                return ResolvedGenericStruct{
                    false, it->second.owner_module, find_root_alias_for_module(it->second.owner_module),
                    &it->second.decl, &it->second.import_aliases};
            }
            return std::nullopt;
        }

        if (ctx.is_local) {
            if (const auto it = local_generic_structs_.find(std::string(name));
                it != local_generic_structs_.end()) {
                return ResolvedGenericStruct{true, mod_.module_name, {}, it->second, nullptr};
            }
            return std::nullopt;
        }

        // Unqualified inside an imported template: resolve in ctx.owner_module
        if (imports_ != nullptr) {
            const std::string canon_key = ctx.owner_module + "::" + std::string(name);
            if (const auto it = imports_->canonical_generic_structs.find(canon_key);
                it != imports_->canonical_generic_structs.end()) {
                return ResolvedGenericStruct{
                    false, it->second.owner_module, find_root_alias_for_module(it->second.owner_module),
                    &it->second.decl, &it->second.import_aliases};
            }
        }
        return std::nullopt;
    }

    std::optional<ResolvedGenericFunc> resolve_generic_func(
        std::string_view callee_id,
        const TemplateContext& ctx) const {
        if (const auto q = split_qualified_name(callee_id); q.has_value()) {
            if (imports_ == nullptr) {
                return std::nullopt;
            }
            if (ctx.is_local) {
                if (const auto* view = imports_->find_module_by_alias(q->alias); view != nullptr) {
                    if (const auto* gf = view->find_generic_func(q->local); gf != nullptr) {
                        return ResolvedGenericFunc{
                            false, gf->owner_module, view->alias, &gf->decl, &gf->import_aliases};
                    }
                }
                return std::nullopt;
            }
            std::string target_mod(q->alias);
            if (ctx.owner_import_aliases != nullptr) {
                if (const auto it = ctx.owner_import_aliases->find(std::string(q->alias));
                    it != ctx.owner_import_aliases->end()) {
                    target_mod = it->second;
                }
            }
            const std::string canon_key = target_mod + "::" + std::string(q->local);
            if (const auto it = imports_->canonical_generic_funcs.find(canon_key);
                it != imports_->canonical_generic_funcs.end()) {
                return ResolvedGenericFunc{
                    false, it->second.owner_module, find_root_alias_for_module(it->second.owner_module),
                    &it->second.decl, &it->second.import_aliases};
            }
            return std::nullopt;
        }

        if (ctx.is_local) {
            if (const auto it = local_generic_funcs_.find(std::string(callee_id));
                it != local_generic_funcs_.end()) {
                return ResolvedGenericFunc{true, mod_.module_name, {}, it->second, nullptr};
            }
            return std::nullopt;
        }

        if (imports_ != nullptr) {
            const std::string canon_key = ctx.owner_module + "::" + std::string(callee_id);
            if (const auto it = imports_->canonical_generic_funcs.find(canon_key);
                it != imports_->canonical_generic_funcs.end()) {
                return ResolvedGenericFunc{
                    false, it->second.owner_module, find_root_alias_for_module(it->second.owner_module),
                    &it->second.decl, &it->second.import_aliases};
            }
        }
        return std::nullopt;
    }

    // =========================================================================
    // Phase 1: Strict Validation
    // =========================================================================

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
            case TypeKind::Mutex:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle:
                if (t.elem) validate_type_refs(*t.elem, scope, ctx, path + ".elem", depth + 1);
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
                            ErrorCode::ArityMismatch,
                            "TypeArgCountMismatch",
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
                    }
                },
                stmts[i].node);
        }
    }

    void validate_all_decls() {
        const std::unordered_set<std::string> empty_scope;

        for (size_t i = 0; i < mod_.structs.size(); ++i) {
            const auto& s = mod_.structs[i];
            const std::string spath = "$.structs[" + std::to_string(i) + "]";
            std::unordered_set<std::string> scope;
            validate_type_params(s.type_params, spath, scope);
            for (size_t j = 0; j < s.fields.size(); ++j) {
                validate_type_refs(s.fields[j].type, scope, root_ctx_,
                                   spath + ".fields[" + std::to_string(j) + "].type");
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
            validate_stmts_refs(fn.body, scope, root_ctx_, fpath + ".body");
        }

        for (size_t i = 0; i < mod_.tests.size(); ++i) {
            const auto& t = mod_.tests[i];
            const std::string tpath = "$.tests[" + std::to_string(i) + "]";
            if (const auto resolved = resolve_generic_func(t.target_fn_id, root_ctx_);
                resolved.has_value()) {
                diags_.push_back(make_diag(
                    ErrorCode::ArityMismatch,
                    "TypeArgCountMismatch",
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

    std::string rewrite_concrete_symbol_in_ctx(std::string_view sym,
                                               const TemplateContext& ctx,
                                               bool is_type_name) const {
        if (ctx.is_local) {
            return std::string(sym);
        }
        if (const auto q = split_qualified_name(sym); q.has_value()) {
            std::string target_mod(q->alias);
            if (ctx.owner_import_aliases != nullptr) {
                if (const auto it = ctx.owner_import_aliases->find(std::string(q->alias));
                    it != ctx.owner_import_aliases->end()) {
                    target_mod = it->second;
                }
            }
            const std::string root_alias = find_root_alias_for_module(target_mod);
            if (!root_alias.empty()) {
                return root_alias + "::" + std::string(q->local);
            }
            return target_mod + "::" + std::string(q->local);
        }
        // Unqualified symbol inside an imported template: if it is a concrete symbol
        // declared in ctx.owner_module and exposed via root alias, qualify it!
        if (!ctx.alias_in_root.empty() && imports_ != nullptr) {
            if (const auto* view = imports_->find_module_by_alias(ctx.alias_in_root);
                view != nullptr) {
                if (is_type_name) {
                    if (view->find_struct(sym) != nullptr || view->find_enum(sym) != nullptr) {
                        return ctx.alias_in_root + "::" + std::string(sym);
                    }
                } else {
                    if (view->find_func(sym) != nullptr || view->find_global(sym) != nullptr) {
                        return ctx.alias_in_root + "::" + std::string(sym);
                    }
                }
            }
        }
        return std::string(sym);
    }

    std::string instantiate_struct(const ResolvedGenericStruct& resolved,
                                   const std::vector<TelosType>& concrete_args,
                                   const std::string& path,
                                   uint32_t mono_depth) {
        const std::string mangled_args = mangle_type_arg_list(concrete_args);
        const std::string cache_key =
            resolved.owner_module + "::" + resolved.decl->name + "<" + mangled_args + ">";
        if (const auto it = struct_cache_.find(cache_key); it != struct_cache_.end()) {
            return it->second;
        }

        // If imported and the dependency already emitted this concrete public specialization,
        // reuse the exact imported nominal struct type so cross-module signatures stay identical!
        const std::string local_mangled = resolved.decl->name + "__" + mangled_args;
        if (!resolved.is_local && !resolved.alias_in_root.empty() && imports_ != nullptr) {
            if (const auto* view = imports_->find_module_by_alias(resolved.alias_in_root);
                view != nullptr && view->find_struct(local_mangled) != nullptr) {
                const std::string qualified = resolved.alias_in_root + "::" + local_mangled;
                struct_cache_.emplace(cache_key, qualified);
                return qualified;
            }
        }

        const std::string tmpl_key = "struct:" + resolved.owner_module + "::" + resolved.decl->name;
        if (mono_depth > kMaxMonomorphDepth) {
            const bool is_cycle = is_active_cycle(tmpl_key);
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                is_cycle ? "MonomorphizationCycle" : "MonomorphizationDepthExceeded",
                path,
                std::string(is_cycle ? "Polymorphic recursion / monomorphization cycle"
                                     : "Monomorphization nesting depth exceeded") +
                    " while instantiating struct '" + resolved.decl->name + "' (depth > " +
                    std::to_string(kMaxMonomorphDepth) + ")",
                "<= " + std::to_string(kMaxMonomorphDepth),
                std::to_string(mono_depth)));
            return local_mangled;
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
            return local_mangled;
        }

        std::string mangled_name;
        if (resolved.is_local) {
            mangled_name = local_mangled;
        } else {
            const std::string sm = sanitize_ident_segment(resolved.owner_module);
            mangled_name = "M" + std::to_string(sm.size()) + "_" + sm + "__" +
                           resolved.decl->name + "__" + mangled_args;
        }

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
            return mangled_name;
        }

        ++total_instantiations_;
        generated_struct_names_.insert(mangled_name);
        // Insert into cache BEFORE recursing so self-referential (e.g. Box<Node<T>>) terminates!
        struct_cache_.emplace(cache_key, mangled_name);

        SubstMap subst;
        subst.reserve(resolved.decl->type_params.size());
        for (size_t i = 0; i < resolved.decl->type_params.size(); ++i) {
            subst.emplace(resolved.decl->type_params[i], concrete_args[i]);
        }

        TemplateContext child_ctx;
        child_ctx.is_local = resolved.is_local;
        child_ctx.owner_module = resolved.owner_module;
        child_ctx.alias_in_root = resolved.alias_in_root;
        child_ctx.owner_import_aliases = resolved.owner_import_aliases;

        ++active_template_counts_[tmpl_key];

        StructDecl specialized;
        specialized.name = mangled_name;
        specialized.visibility = resolved.is_local ? resolved.decl->visibility : Visibility::Public;
        specialized.fields.reserve(resolved.decl->fields.size());
        for (size_t i = 0; i < resolved.decl->fields.size(); ++i) {
            FieldDecl fd;
            fd.name = resolved.decl->fields[i].name;
            fd.type = substitute_type(
                resolved.decl->fields[i].type, subst, child_ctx,
                path + ".field(" + fd.name + ")", 0, mono_depth + 1);
            specialized.fields.push_back(std::move(fd));
        }

        decrement_active_template(tmpl_key);

        generated_structs_.push_back(std::move(specialized));
        return mangled_name;
    }

    std::string instantiate_func(const ResolvedGenericFunc& resolved,
                                 const std::vector<TelosType>& concrete_args,
                                 const std::string& path,
                                 uint32_t mono_depth) {
        const std::string mangled_args = mangle_type_arg_list(concrete_args);
        const std::string cache_key =
            resolved.owner_module + "::" + resolved.decl->id + "<" + mangled_args + ">";
        if (const auto it = func_cache_.find(cache_key); it != func_cache_.end()) {
            return it->second;
        }

        const std::string tmpl_key = "fn:" + resolved.owner_module + "::" + resolved.decl->id;
        if (mono_depth > kMaxMonomorphDepth) {
            const bool is_cycle = is_active_cycle(tmpl_key);
            diags_.push_back(make_diag(
                ErrorCode::DepthLimitExceeded,
                is_cycle ? "MonomorphizationCycle" : "MonomorphizationDepthExceeded",
                path,
                std::string(is_cycle ? "Polymorphic recursion / monomorphization cycle"
                                     : "Monomorphization nesting depth exceeded") +
                    " while instantiating function '" + resolved.decl->id + "' (depth > " +
                    std::to_string(kMaxMonomorphDepth) + ")",
                "<= " + std::to_string(kMaxMonomorphDepth),
                std::to_string(mono_depth)));
            return resolved.decl->id + "__" + mangled_args;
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
            return resolved.decl->id + "__" + mangled_args;
        }

        std::string mangled_id;
        std::string mangled_name;
        if (resolved.is_local) {
            mangled_id = resolved.decl->id + "__" + mangled_args;
            mangled_name = resolved.decl->name + "__" + mangled_args;
        } else {
            const std::string sm = sanitize_ident_segment(resolved.owner_module);
            const std::string sid = sanitize_ident_segment(resolved.decl->id);
            mangled_id = "fn:M" + std::to_string(sm.size()) + "_" + sm + "__" + sid + "__" + mangled_args;
            mangled_name = "M" + std::to_string(sm.size()) + "_" + sm + "__" +
                           resolved.decl->name + "__" + mangled_args;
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
            return mangled_id;
        }

        ++total_instantiations_;
        generated_fn_ids_.insert(mangled_id);
        generated_fn_names_.insert(mangled_name);
        // Register in cache BEFORE recursing so monomorphic recursive generic functions terminate!
        func_cache_.emplace(cache_key, mangled_id);

        SubstMap subst;
        subst.reserve(resolved.decl->type_params.size());
        for (size_t i = 0; i < resolved.decl->type_params.size(); ++i) {
            subst.emplace(resolved.decl->type_params[i], concrete_args[i]);
        }

        TemplateContext child_ctx;
        child_ctx.is_local = resolved.is_local;
        child_ctx.owner_module = resolved.owner_module;
        child_ctx.alias_in_root = resolved.alias_in_root;
        child_ctx.owner_import_aliases = resolved.owner_import_aliases;

        ++active_template_counts_[tmpl_key];

        FuncDecl specialized;
        specialized.id = mangled_id;
        specialized.name = mangled_name;
        specialized.export_c = false;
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

        specialized.body = substitute_stmts(
            resolved.decl->body, subst, child_ctx, path + ".body", 0, mono_depth + 1);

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
            case TypeKind::Struct: {
                TelosType out = t;
                out.name = rewrite_concrete_symbol_in_ctx(t.name, ctx, /*is_type_name=*/true);
                return out;
            }
            case TypeKind::Enum: {
                TelosType out = t;
                out.name = rewrite_concrete_symbol_in_ctx(t.name, ctx, /*is_type_name=*/true);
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
            case TypeKind::Mutex:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle: {
                TelosType out = t;
                if (out.elem) {
                    out.elem = std::make_unique<TelosType>(substitute_type(
                        *out.elem, subst, ctx, path + ".elem", type_depth + 1, mono_depth));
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
                    std::string rewritten_callee =
                        rewrite_concrete_symbol_in_ctx(node.callee_id, ctx, /*is_type_name=*/false);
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
                    std::string rewritten_type =
                        rewrite_concrete_symbol_in_ctx(node.type_name, ctx, /*is_type_name=*/true);
                    return Expr::make_struct_init(std::move(rewritten_type), std::move(new_vals));
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    std::string rewritten_enum =
                        rewrite_concrete_symbol_in_ctx(node.enum_name, ctx, /*is_type_name=*/true);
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
                    return Expr::make_buf_alloc(std::move(et), std::move(len));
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
                    std::string rewritten_callee =
                        rewrite_concrete_symbol_in_ctx(node.callee_id, ctx, /*is_type_name=*/false);
                    return Expr::make_spawn(std::move(rewritten_callee), std::move(new_args));
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    if (!ctx.is_local && node.name.find("::") != std::string::npos) {
                        return Expr::make_var(
                            rewrite_concrete_symbol_in_ctx(node.name, ctx, /*is_type_name=*/false));
                    }
                    return Expr(node);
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
            return stmts;
        }
        std::vector<Stmt> out;
        out.reserve(stmts.size());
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
                        return Stmt(std::move(copy));
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        return Stmt(Stmt::Assign{
                            node.name,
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
                            node.var_name,
                            node.field_name,
                            substitute_expr(node.value, subst, ctx, spath + ".value", 0, mono_depth));
                    } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                        return Stmt::make_deref_assign(
                            node.var_name,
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
                            arm.body = substitute_stmts(
                                node.arms[j].body, subst, ctx,
                                spath + ".arms[" + std::to_string(j) + "].body",
                                stmt_depth + 1, mono_depth);
                            copy.arms.push_back(std::move(arm));
                        }
                        return Stmt(std::move(copy));
                    } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                        return Stmt::make_slice_set(
                            node.var_name,
                            substitute_expr(node.index, subst, ctx, spath + ".index", 0, mono_depth),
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
                    } else {
                        // Stmt::WithLock
                        return Stmt::make_with_lock(
                            substitute_expr(node.mutex_expr, subst, ctx, spath + ".mutex_expr", 0, mono_depth),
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
