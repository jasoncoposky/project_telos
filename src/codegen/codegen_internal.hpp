#pragma once

#include "telos/ir.hpp"
#include "telos/verifier.hpp"

#include <cstdint>
#include <string>

namespace telos::codegen_detail {

inline const TelosType& unwrap_own(const TelosType& t) noexcept {
    const TelosType* cur = &t;
    while (cur->kind == TypeKind::Own && cur->elem != nullptr) {
        cur = cur->elem.get();
    }
    return *cur;
}

inline bool is_aggregate_telos_type(const TelosType& t) noexcept {
    const TypeKind k = unwrap_own(t).kind;
    return k == TypeKind::Struct || k == TypeKind::Enum ||
           k == TypeKind::Result || k == TypeKind::Slice ||
           k == TypeKind::MutSlice || k == TypeKind::Buf ||
           k == TypeKind::StackBuf || k == TypeKind::Arena ||
           k == TypeKind::Mutex || k == TypeKind::CondVar ||
           k == TypeKind::RwLock || k == TypeKind::Vec;
}

// Strictly injective, prefix-free type mangling yielding valid C/C++ identifiers.
// - Primitives: lowercase tokens (`void`, `bool`, `i32`, `i64`, `u8`, `u32`, `u64`, `f32`, `f64`, `str_z`)
// - User types: uppercase tag + decimal length + `_` + exact name (`S<n>_<name>`, `E<n>_<name>`, `H<n>_<name>`)
// - Compound constructors: uppercase prefix tag + `_` + mangled children
//   (`L_`, `MS_`, `B_`, `F_`, `X_`, `A_`, `T_`, `R_`, `O_`, `K_`, `M_`)
// Because every production has a distinct prefix and self-delimits its exact span,
// no two distinct TelosType trees can ever collide.
inline std::string mangle_type_injective(const TelosType& t, uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return "void";
    }
    switch (t.kind) {
        case TypeKind::Void:
            return "void";
        case TypeKind::Bool:
            return "bool";
        case TypeKind::I32:
            return "i32";
        case TypeKind::I64:
            return "i64";
        case TypeKind::U8:
            return "u8";
        case TypeKind::U32:
            return "u32";
        case TypeKind::U64:
            return "u64";
        case TypeKind::F32:
            return "f32";
        case TypeKind::F64:
            return "f64";
        case TypeKind::StrZ:
            return "str_z";
        case TypeKind::Struct:
            return "S" + std::to_string(t.name.size()) + "_" + t.name;
        case TypeKind::Enum:
            return "E" + std::to_string(t.name.size()) + "_" + t.name;
        case TypeKind::Handle:
            return (t.is_linear ? "LH" : "H") + std::to_string(t.name.size()) + "_" + t.name;
        case TypeKind::StackBuf:
            return "SB" + std::to_string(t.array_len) + "_" +
                   (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Arena:
            return "AR";
        case TypeKind::Slice:
            return "L_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::MutSlice:
            return "MS_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Box:
            return "B_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Buf:
            return "F_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Mutex:
            return "X_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::CondVar:
            return "CV";
        case TypeKind::RwLock:
            return "RW_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Arc:
            return "AC_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Vec:
            return "VC_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::FnPtr: {
            std::string s = "FP" + std::to_string(t.fn_params.size()) + "_";
            for (const auto& p : t.fn_params) {
                s += mangle_type_injective(p, depth + 1);
                s.push_back('_');
            }
            s += "R_";
            s += (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
            s += "_E" + std::to_string(static_cast<uint32_t>(t.fn_effects));
            return s;
        }
        case TypeKind::Atomic:
            return "A_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::ThreadHandle:
            return "T_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Result:
            return "R_" +
                   (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void")) + "_" +
                   (t.err_type ? mangle_type_injective(*t.err_type, depth + 1) : std::string("void"));
        case TypeKind::Own:
            return "O_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Ref:
            return "K_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::MutRef:
            return "M_" + (t.elem ? mangle_type_injective(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::TypeParam:
            return "TP" + std::to_string(t.name.size()) + "_" + t.name;
        case TypeKind::TypeApp:
            return "TA" + std::to_string(t.name.size()) + "_" + t.name;
    }
    return "void";
}

[[nodiscard]] std::string emit_c_header_for_module(const TelosModule& mod);
[[nodiscard]] std::string emit_c_header_for_workspace(const VerifiedWorkspace& ws);

}  // namespace telos::codegen_detail
