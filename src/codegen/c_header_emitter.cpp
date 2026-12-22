#include "codegen_internal.hpp"

#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace telos::codegen_detail {

namespace {

bool is_c_or_cpp_keyword(std::string_view s) noexcept {
    static const std::unordered_set<std::string_view> kKeywords = {
        "alignas", "alignof", "and", "and_eq", "asm", "auto", "bitand", "bitor",
        "bool", "break", "case", "catch", "char", "char8_t", "char16_t", "char32_t",
        "class", "compl", "concept", "const", "consteval", "constexpr", "constinit",
        "const_cast", "continue", "co_await", "co_return", "co_yield", "decltype",
        "default", "delete", "do", "double", "dynamic_cast", "else", "enum",
        "explicit", "export", "extern", "false", "float", "for", "friend", "goto",
        "if", "inline", "int", "long", "mutable", "namespace", "new", "noexcept",
        "not", "not_eq", "nullptr", "operator", "or", "or_eq", "private",
        "protected", "public", "register", "reinterpret_cast", "requires",
        "restrict", "return", "short", "signed", "sizeof", "static",
        "static_assert", "static_cast", "struct", "switch", "template", "this",
        "thread_local", "throw", "true", "try", "typedef", "typeid", "typename",
        "typeof", "union", "unsigned", "using", "virtual", "void", "volatile",
        "wchar_t", "while", "xor", "xor_eq",
    };
    return kKeywords.contains(s);
}

std::string sanitize_ident_for_c(const std::string& name) {
    if (is_c_or_cpp_keyword(name)) {
        return name + "_";
    }
    return name;
}

class CHeaderEmitter {
public:
    explicit CHeaderEmitter(const TelosModule& mod) : mod_(mod) {
        for (const auto& sd : mod_.structs) {
            struct_map_.emplace(sd.name, &sd);
            decl_names_.insert(sd.name);
        }
        for (const auto& ed : mod_.enums) {
            enum_map_.emplace(ed.name, &ed);
            decl_names_.insert(ed.name);
        }
    }

    std::string emit() {
        // Emit declared structs & enums in topological order first
        for (const auto& sd : mod_.structs) {
            emit_struct(sd.name);
        }
        for (const auto& ed : mod_.enums) {
            emit_enum(ed.name);
        }
        // Emit any types referenced by exported C function signatures (Handles, Slices, Results)
        for (const auto& fn : mod_.functions) {
            if (!fn.export_c || fn.name == "main") {
                continue;
            }
            emit_type_deps(fn.ret_type);
            for (const auto& p : fn.params) {
                emit_type_deps(p.type);
            }
        }
        // Drain any forward-declared Result/Slice definitions deferred to break cycles
        for (size_t i = 0; i < deferred_types_.size(); ++i) {
            emit_type_deps(deferred_types_[i]);
        }

        std::ostringstream oss;
        oss << "#pragma once\n"
            << "#include <stdbool.h>\n"
            << "#include <stdint.h>\n"
            << "#include <stddef.h>\n"
            << "\n"
            << "#ifndef TELOS_RESTRICT\n"
            << "#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 199901L\n"
            << "#define TELOS_RESTRICT restrict\n"
            << "#elif defined(__GNUC__) || defined(__clang__)\n"
            << "#define TELOS_RESTRICT __restrict__\n"
            << "#else\n"
            << "#define TELOS_RESTRICT\n"
            << "#endif\n"
            << "#endif\n"
            << "\n"
            << "#ifdef __cplusplus\n"
            << "extern \"C\" {\n"
            << "#endif\n"
            << "\n";

        const std::string defs = defs_.str();
        if (!defs.empty()) {
            oss << defs << "\n";
        }

        for (const auto& fn : mod_.functions) {
            if (!fn.export_c || fn.name == "main") {
                continue;
            }
            oss << c_type_name(fn.ret_type, /*elaborated_agg=*/false) << ' ' << fn.name << '(';
            if (fn.params.empty()) {
                oss << "void";
            } else {
                for (size_t i = 0; i < fn.params.size(); ++i) {
                    if (i > 0) {
                        oss << ", ";
                    }
                    oss << c_param_type_name(fn.params[i].type) << ' '
                        << sanitize_ident_for_c(fn.params[i].name);
                }
            }
            oss << ");\n";
        }

        oss << "\n"
            << "#ifdef __cplusplus\n"
            << "}\n"
            << "#endif\n";
        return oss.str();
    }

private:
    std::string c_handle_name(const std::string& tag) const {
        if (!decl_names_.contains(tag)) {
            return tag;
        }
        std::string candidate = "telos_handle_" + tag;
        while (decl_names_.contains(candidate)) {
            candidate.push_back('_');
        }
        return candidate;
    }

    std::string c_slice_typedef_name(const TelosType& t) const {
        return "telos_slice_" +
               (t.elem ? mangle_type_injective(*t.elem) : std::string("void"));
    }

    std::string c_mut_slice_typedef_name(const TelosType& t) const {
        return "telos_mut_slice_" +
               (t.elem ? mangle_type_injective(*t.elem) : std::string("void"));
    }

    std::string c_buf_typedef_name(const TelosType& t) const {
        return "telos_buf_" +
               (t.elem ? mangle_type_injective(*t.elem) : std::string("void"));
    }

    std::string c_result_typedef_name(const TelosType& t) const {
        return "telos_result_" +
               (t.elem ? mangle_type_injective(*t.elem) : std::string("void")) + "_" +
               (t.err_type ? mangle_type_injective(*t.err_type) : std::string("void"));
    }

    static bool is_c_pointer_type(const TelosType& inner) noexcept {
        switch (inner.kind) {
            case TypeKind::StrZ:
            case TypeKind::Box:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Mutex:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle:
                return true;
            default:
                return false;
        }
    }

    std::string c_const_ptr_to(const TelosType& elem, bool elaborated_agg) const {
        const TelosType& inner = unwrap_own(elem);
        if (is_c_pointer_type(inner)) {
            return c_type_name(inner, elaborated_agg) + " const*";
        }
        return "const " + c_type_name(inner, elaborated_agg) + "*";
    }

    std::string c_mut_ptr_to(const TelosType& elem, bool elaborated_agg) const {
        const TelosType& inner = unwrap_own(elem);
        return c_type_name(inner, elaborated_agg) + "*";
    }

    // When `elaborated_agg` is true (inside struct/union member declarations), prefix aggregate
    // types with `struct ` so C++20 compiles even when a member/variant shares a type name
    // (e.g., `enum Shape { Point(Point) }` -> `struct Point Point;`).
    std::string c_type_name(const TelosType& t, bool elaborated_agg) const {
        switch (t.kind) {
            case TypeKind::Void:
                return "void";
            case TypeKind::Bool:
                return "bool";
            case TypeKind::I32:
                return "int32_t";
            case TypeKind::I64:
                return "int64_t";
            case TypeKind::U8:
                return "uint8_t";
            case TypeKind::U32:
                return "uint32_t";
            case TypeKind::U64:
                return "uint64_t";
            case TypeKind::F32:
                return "float";
            case TypeKind::F64:
                return "double";
            case TypeKind::StrZ:
                return "const char*";
            case TypeKind::Struct:
            case TypeKind::Enum:
                return elaborated_agg ? ("struct " + t.name) : t.name;
            case TypeKind::Handle:
                return c_handle_name(t.name);
            case TypeKind::Own:
                return t.elem ? c_type_name(*t.elem, elaborated_agg) : std::string("void");
            case TypeKind::Ref:
                return t.elem ? c_const_ptr_to(*t.elem, elaborated_agg) : std::string("const void*");
            case TypeKind::MutRef:
                return t.elem ? c_mut_ptr_to(*t.elem, elaborated_agg) : std::string("void*");
            case TypeKind::Box:
                return t.elem ? c_mut_ptr_to(*t.elem, elaborated_agg) : std::string("void*");
            case TypeKind::Slice: {
                const std::string sname = c_slice_typedef_name(t);
                return elaborated_agg ? ("struct " + sname) : sname;
            }
            case TypeKind::MutSlice: {
                const std::string sname = c_mut_slice_typedef_name(t);
                return elaborated_agg ? ("struct " + sname) : sname;
            }
            case TypeKind::Buf: {
                const std::string bname = c_buf_typedef_name(t);
                return elaborated_agg ? ("struct " + bname) : bname;
            }
            case TypeKind::Result: {
                const std::string rname = c_result_typedef_name(t);
                return elaborated_agg ? ("struct " + rname) : rname;
            }
            case TypeKind::Mutex:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle:
                return "void*";
        }
        return "void";
    }

    std::string c_param_type_name(const TelosType& t) const {
        if (t.kind == TypeKind::MutRef) {
            return c_type_name(t, /*elaborated_agg=*/false) + " TELOS_RESTRICT";
        }
        return c_type_name(t, /*elaborated_agg=*/false);
    }

    bool reaches_in_progress(const TelosType& t,
                             std::unordered_set<std::string>& seen,
                             uint32_t depth = 0) const {
        if (depth > kMaxTypeDepth) {
            return false;
        }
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
            case TypeKind::Handle:
            case TypeKind::ThreadHandle:
                return false;
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Slice:
            case TypeKind::MutSlice:
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::Mutex:
            case TypeKind::Atomic:
                return t.elem && reaches_in_progress(*t.elem, seen, depth + 1);
            case TypeKind::Result:
                return (t.elem && reaches_in_progress(*t.elem, seen, depth + 1)) ||
                       (t.err_type && reaches_in_progress(*t.err_type, seen, depth + 1));
            case TypeKind::Struct: {
                if (in_progress_structs_.contains(t.name)) {
                    return true;
                }
                if (!seen.insert("struct:" + t.name).second) {
                    return false;
                }
                auto it = struct_map_.find(t.name);
                if (it == struct_map_.end()) {
                    return false;
                }
                for (const auto& f : it->second->fields) {
                    if (reaches_in_progress(f.type, seen, depth + 1)) {
                        return true;
                    }
                }
                return false;
            }
            case TypeKind::Enum: {
                if (in_progress_enums_.contains(t.name)) {
                    return true;
                }
                if (!seen.insert("enum:" + t.name).second) {
                    return false;
                }
                auto it = enum_map_.find(t.name);
                if (it == enum_map_.end()) {
                    return false;
                }
                for (const auto& v : it->second->variants) {
                    if (v.payload.has_value() &&
                        reaches_in_progress(*v.payload, seen, depth + 1)) {
                        return true;
                    }
                }
                return false;
            }
        }
        return false;
    }

    void emit_pointer_pointee_deps(const TelosType& elem, uint32_t depth) {
        const TelosType& unwrapped = unwrap_own(elem);
        std::unordered_set<std::string> seen;
        const bool cyclic = reaches_in_progress(unwrapped, seen);
        if (cyclic && unwrapped.kind == TypeKind::Struct &&
            !emitted_.contains("struct:" + unwrapped.name)) {
            if (forward_declared_structs_.insert(unwrapped.name).second) {
                defs_ << "typedef struct " << unwrapped.name << " " << unwrapped.name << ";\n";
            }
        } else if (cyclic && unwrapped.kind == TypeKind::Enum &&
                   !emitted_.contains("enum:" + unwrapped.name)) {
            if (forward_declared_enums_.insert(unwrapped.name).second) {
                defs_ << "typedef struct " << unwrapped.name << " " << unwrapped.name << ";\n";
            }
        } else if (cyclic && unwrapped.kind == TypeKind::Result) {
            const std::string rname = c_result_typedef_name(unwrapped);
            if (!emitted_.contains("result:" + rname)) {
                if (forward_declared_results_.insert(rname).second) {
                    defs_ << "typedef struct " << rname << " " << rname << ";\n";
                    deferred_types_.push_back(unwrapped);
                }
            }
        } else if (cyclic && unwrapped.kind == TypeKind::Slice) {
            const std::string inner_sname = c_slice_typedef_name(unwrapped);
            if (!emitted_.contains("slice:" + inner_sname)) {
                if (forward_declared_slices_.insert(inner_sname).second) {
                    defs_ << "typedef struct " << inner_sname << " " << inner_sname << ";\n";
                    deferred_types_.push_back(unwrapped);
                }
            }
        } else if (cyclic && unwrapped.kind == TypeKind::MutSlice) {
            const std::string inner_msname = c_mut_slice_typedef_name(unwrapped);
            if (!emitted_.contains("mut_slice:" + inner_msname)) {
                if (forward_declared_mut_slices_.insert(inner_msname).second) {
                    defs_ << "typedef struct " << inner_msname << " " << inner_msname << ";\n";
                    deferred_types_.push_back(unwrapped);
                }
            }
        } else if (cyclic && unwrapped.kind == TypeKind::Buf) {
            const std::string inner_bname = c_buf_typedef_name(unwrapped);
            if (!emitted_.contains("buf:" + inner_bname)) {
                if (forward_declared_bufs_.insert(inner_bname).second) {
                    defs_ << "typedef struct " << inner_bname << " " << inner_bname << ";\n";
                    deferred_types_.push_back(unwrapped);
                }
            }
        } else {
            emit_type_deps(elem, depth + 1);
        }
    }

    void emit_type_deps(const TelosType& t, uint32_t depth = 0) {
        if (depth > kMaxTypeDepth) {
            return;
        }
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
            case TypeKind::Mutex:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle:
                break;
            case TypeKind::Handle: {
                const std::string hname = c_handle_name(t.name);
                if (emitted_.insert("handle:" + hname).second) {
                    defs_ << "typedef void* " << hname << ";\n";
                }
                break;
            }
            case TypeKind::Struct:
                emit_struct(t.name);
                break;
            case TypeKind::Enum:
                emit_enum(t.name);
                break;
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
                if (t.elem) emit_type_deps(*t.elem, depth + 1);
                break;
            case TypeKind::Box:
                if (t.elem) emit_pointer_pointee_deps(*t.elem, depth);
                break;
            case TypeKind::Slice:
                if (t.elem) {
                    const std::string sname = c_slice_typedef_name(t);
                    if (emitted_.contains("slice:" + sname)) {
                        break;
                    }
                    emit_pointer_pointee_deps(*t.elem, depth);
                    if (emitted_.insert("slice:" + sname).second) {
                        const std::string ptr_ty = c_const_ptr_to(*t.elem, /*elaborated_agg=*/true);
                        if (forward_declared_slices_.contains(sname)) {
                            defs_ << "struct " << sname << " { " << ptr_ty
                                  << " data; int64_t len; };\n";
                        } else {
                            defs_ << "typedef struct " << sname << " { " << ptr_ty
                                  << " data; int64_t len; } " << sname << ";\n";
                        }
                    }
                }
                break;
            case TypeKind::MutSlice:
                if (t.elem) {
                    const std::string sname = c_mut_slice_typedef_name(t);
                    if (emitted_.contains("mut_slice:" + sname)) {
                        break;
                    }
                    emit_pointer_pointee_deps(*t.elem, depth);
                    if (emitted_.insert("mut_slice:" + sname).second) {
                        const std::string ptr_ty = c_mut_ptr_to(*t.elem, /*elaborated_agg=*/true);
                        if (forward_declared_mut_slices_.contains(sname)) {
                            defs_ << "struct " << sname << " { " << ptr_ty
                                  << " data; int64_t len; };\n";
                        } else {
                            defs_ << "typedef struct " << sname << " { " << ptr_ty
                                  << " data; int64_t len; } " << sname << ";\n";
                        }
                    }
                }
                break;
            case TypeKind::Buf:
                if (t.elem) {
                    const std::string bname = c_buf_typedef_name(t);
                    if (emitted_.contains("buf:" + bname)) {
                        break;
                    }
                    emit_pointer_pointee_deps(*t.elem, depth);
                    if (emitted_.insert("buf:" + bname).second) {
                        const std::string ptr_ty = c_mut_ptr_to(*t.elem, /*elaborated_agg=*/true);
                        if (forward_declared_bufs_.contains(bname)) {
                            defs_ << "struct " << bname << " { " << ptr_ty
                                  << " data; int64_t len; };\n";
                        } else {
                            defs_ << "typedef struct " << bname << " { " << ptr_ty
                                  << " data; int64_t len; } " << bname << ";\n";
                        }
                    }
                }
                break;
            case TypeKind::Result:
                if (t.elem && t.err_type) {
                    const std::string rname = c_result_typedef_name(t);
                    if (emitted_.contains("result:" + rname)) {
                        break;
                    }
                    emit_type_deps(*t.elem, depth + 1);
                    emit_type_deps(*t.err_type, depth + 1);
                    if (emitted_.insert("result:" + rname).second) {
                        const bool was_fwd = forward_declared_results_.contains(rname);
                        if (was_fwd) {
                            defs_ << "struct " << rname << " {\n";
                        } else {
                            defs_ << "typedef struct " << rname << " {\n";
                        }
                        defs_ << "    int32_t tag;\n"
                              << "    union {\n"
                              << "        " << c_type_name(*t.elem, /*elaborated_agg=*/true)
                              << " ok;\n"
                              << "        " << c_type_name(*t.err_type, /*elaborated_agg=*/true)
                              << " err;\n"
                              << "    } payload;\n";
                        if (was_fwd) {
                            defs_ << "};\n";
                        } else {
                            defs_ << "} " << rname << ";\n";
                        }
                    }
                }
                break;
        }
    }

    void emit_struct(const std::string& name) {
        if (emitted_.contains("struct:" + name) || in_progress_structs_.contains(name)) {
            return;
        }
        auto it = struct_map_.find(name);
        if (it == struct_map_.end()) {
            return;
        }
        in_progress_structs_.insert(name);
        const StructDecl& sd = *it->second;
        for (const auto& f : sd.fields) {
            emit_type_deps(f.type);
        }
        in_progress_structs_.erase(name);

        if (!emitted_.insert("struct:" + name).second) {
            return;
        }
        const bool was_fwd = forward_declared_structs_.contains(name);
        if (was_fwd) {
            defs_ << "struct " << sd.name << " {";
        } else {
            defs_ << "typedef struct " << sd.name << " {";
        }
        if (sd.fields.empty()) {
            defs_ << " uint8_t _telos_empty;";
        } else {
            for (const auto& f : sd.fields) {
                defs_ << " " << c_type_name(f.type, /*elaborated_agg=*/true) << " "
                      << sanitize_ident_for_c(f.name) << ";";
            }
        }
        if (was_fwd) {
            defs_ << " };\n";
        } else {
            defs_ << " } " << sd.name << ";\n";
        }
    }

    void emit_enum(const std::string& name) {
        if (emitted_.contains("enum:" + name) || in_progress_enums_.contains(name)) {
            return;
        }
        auto it = enum_map_.find(name);
        if (it == enum_map_.end()) {
            return;
        }
        in_progress_enums_.insert(name);
        const EnumDecl& ed = *it->second;
        bool has_payload = false;
        for (const auto& v : ed.variants) {
            if (v.payload.has_value()) {
                has_payload = true;
                emit_type_deps(*v.payload);
            }
        }
        in_progress_enums_.erase(name);

        if (!emitted_.insert("enum:" + name).second) {
            return;
        }

        defs_ << "enum " << ed.name << "_Tag {\n";
        for (size_t i = 0; i < ed.variants.size(); ++i) {
            defs_ << "    " << ed.name << "_" << ed.variants[i].name << " = " << i;
            if (i + 1 < ed.variants.size()) {
                defs_ << ",";
            }
            defs_ << "\n";
        }
        defs_ << "};\n";

        const bool was_fwd = forward_declared_enums_.contains(name);
        if (has_payload) {
            if (was_fwd) {
                defs_ << "struct " << ed.name << " {\n";
            } else {
                defs_ << "typedef struct " << ed.name << " {\n";
            }
            defs_ << "    int32_t tag;\n"
                  << "    union {\n";
            for (const auto& v : ed.variants) {
                if (v.payload.has_value()) {
                    defs_ << "        " << c_type_name(*v.payload, /*elaborated_agg=*/true) << " "
                          << sanitize_ident_for_c(v.name) << ";\n";
                }
            }
            defs_ << "    } payload;\n";
            if (was_fwd) {
                defs_ << "};\n";
            } else {
                defs_ << "} " << ed.name << ";\n";
            }
        } else {
            if (was_fwd) {
                defs_ << "struct " << ed.name << " {\n"
                      << "    int32_t tag;\n"
                      << "};\n";
            } else {
                defs_ << "typedef struct " << ed.name << " {\n"
                      << "    int32_t tag;\n"
                      << "} " << ed.name << ";\n";
            }
        }
    }

    const TelosModule& mod_;
    std::unordered_map<std::string, const StructDecl*> struct_map_;
    std::unordered_map<std::string, const EnumDecl*> enum_map_;
    std::unordered_set<std::string> decl_names_;
    std::unordered_set<std::string> emitted_;
    std::unordered_set<std::string> in_progress_structs_;
    std::unordered_set<std::string> forward_declared_structs_;
    std::unordered_set<std::string> in_progress_enums_;
    std::unordered_set<std::string> forward_declared_enums_;
    std::unordered_set<std::string> forward_declared_results_;
    std::unordered_set<std::string> forward_declared_slices_;
    std::unordered_set<std::string> forward_declared_mut_slices_;
    std::unordered_set<std::string> forward_declared_bufs_;
    std::vector<TelosType> deferred_types_;
    std::ostringstream defs_;
};

}  // namespace

std::string emit_c_header_for_module(const TelosModule& mod) {
    CHeaderEmitter emitter(mod);
    return emitter.emit();
}

}  // namespace telos::codegen_detail
