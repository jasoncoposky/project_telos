#include "codegen_internal.hpp"

#include <algorithm>
#include <cctype>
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
    explicit CHeaderEmitter(const TelosModule& mod, std::string include_guard = {})
        : mod_(mod), include_guard_(std::move(include_guard)) {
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
        if (!include_guard_.empty()) {
            oss << "#ifndef " << include_guard_ << "\n"
                << "#define " << include_guard_ << "\n";
        } else {
            oss << "#pragma once\n";
        }
        oss << "#include <stdbool.h>\n"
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
            << "#ifndef TELOS_ALIGNAS\n"
            << "#if defined(__cplusplus) && __cplusplus >= 201103L\n"
            << "#define TELOS_ALIGNAS(N) alignas(N)\n"
            << "#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L\n"
            << "#define TELOS_ALIGNAS(N) _Alignas(N)\n"
            << "#elif defined(__GNUC__) || defined(__clang__)\n"
            << "#define TELOS_ALIGNAS(N) __attribute__((aligned(N)))\n"
            << "#elif defined(_MSC_VER)\n"
            << "#define TELOS_ALIGNAS(N) __declspec(align(N))\n"
            << "#else\n"
            << "#define TELOS_ALIGNAS(N)\n"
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
        if (!include_guard_.empty()) {
            oss << "#endif /* " << include_guard_ << " */\n";
        }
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

    std::string c_fn_ptr_typedef_name(const TelosType& t) const {
        return "telos_fn_" + mangle_type_injective(t);
    }

    static bool is_c_pointer_type(const TelosType& inner) noexcept {
        switch (inner.kind) {
            case TypeKind::StrZ:
            case TypeKind::Box:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Mutex:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Vec:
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
            case TypeKind::Vec:
                return elaborated_agg ? "struct telos_vec" : "telos_vec";
            case TypeKind::StackBuf:
                return t.elem ? c_type_name(*t.elem, elaborated_agg) : std::string("uint8_t");
            case TypeKind::Arena:
                return elaborated_agg ? "struct telos_arena" : "telos_arena";
            case TypeKind::Result: {
                const std::string rname = c_result_typedef_name(t);
                return elaborated_agg ? ("struct " + rname) : rname;
            }
            case TypeKind::Atomic:
                return t.elem ? c_type_name(*t.elem, elaborated_agg) : std::string("uint64_t");
            case TypeKind::CondVar:
                return elaborated_agg ? "struct telos_condvar" : "telos_condvar";
            case TypeKind::FnPtr:
                return c_fn_ptr_typedef_name(t);
            case TypeKind::Mutex:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::ThreadHandle:
                return "void*";
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                return "void";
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
            case TypeKind::Arena:
            case TypeKind::CondVar:
            case TypeKind::ThreadHandle:
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                return false;
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Slice:
            case TypeKind::MutSlice:
            case TypeKind::Box:
            case TypeKind::Buf:
            case TypeKind::StackBuf:
            case TypeKind::Mutex:
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Vec:
            case TypeKind::Atomic:
                return t.elem && reaches_in_progress(*t.elem, seen, depth + 1);
            case TypeKind::FnPtr: {
                if (t.elem && reaches_in_progress(*t.elem, seen, depth + 1)) {
                    return true;
                }
                for (const auto& p : t.fn_params) {
                    if (reaches_in_progress(p, seen, depth + 1)) {
                        return true;
                    }
                }
                return false;
            }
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
            case TypeKind::RwLock:
            case TypeKind::Arc:
            case TypeKind::Atomic:
            case TypeKind::ThreadHandle:
            case TypeKind::TypeParam:
            case TypeKind::TypeApp:
                break;
            case TypeKind::CondVar: {
                if (emitted_.insert("condvar:telos_condvar").second) {
                    defs_ << "#ifndef TELOS_TYPE_telos_condvar_DEFINED\n"
                          << "#define TELOS_TYPE_telos_condvar_DEFINED\n"
                          << "typedef struct telos_condvar { uint64_t _opaque[6]; } telos_condvar;\n"
                          << "#endif\n";
                }
                break;
            }
            case TypeKind::Vec: {
                if (emitted_.insert("vec:telos_vec").second) {
                    defs_ << "#ifndef TELOS_TYPE_telos_vec_DEFINED\n"
                          << "#define TELOS_TYPE_telos_vec_DEFINED\n"
                          << "typedef struct telos_vec { void* data; int64_t len; int64_t cap; } telos_vec;\n"
                          << "#endif\n";
                }
                break;
            }
            case TypeKind::FnPtr: {
                const std::string fname = c_fn_ptr_typedef_name(t);
                if (emitted_.contains("fnptr:" + fname)) {
                    break;
                }
                if (t.elem) {
                    emit_type_deps(*t.elem, depth + 1);
                }
                for (const auto& p : t.fn_params) {
                    emit_type_deps(p, depth + 1);
                }
                if (emitted_.insert("fnptr:" + fname).second) {
                    const std::string ret_s =
                        t.elem ? c_type_name(*t.elem, /*elaborated_agg=*/false) : std::string("void");
                    defs_ << "#ifndef TELOS_TYPE_" << fname << "_DEFINED\n"
                          << "#define TELOS_TYPE_" << fname << "_DEFINED\n"
                          << "typedef " << ret_s << " (*" << fname << ")(";
                    if (t.fn_params.empty()) {
                        defs_ << "void";
                    } else {
                        for (size_t i = 0; i < t.fn_params.size(); ++i) {
                            if (i > 0) {
                                defs_ << ", ";
                            }
                            defs_ << c_param_type_name(t.fn_params[i]);
                        }
                    }
                    defs_ << ");\n#endif\n";
                }
                break;
            }
            case TypeKind::Handle: {
                const std::string hname = c_handle_name(t.name);
                if (emitted_.insert("handle:" + hname).second) {
                    defs_ << "#ifndef TELOS_TYPE_" << hname << "_DEFINED\n"
                          << "#define TELOS_TYPE_" << hname << "_DEFINED\n"
                          << "typedef void* " << hname << ";\n"
                          << "#endif\n";
                }
                break;
            }
            case TypeKind::Arena: {
                if (emitted_.insert("arena:telos_arena").second) {
                    defs_ << "#ifndef TELOS_TYPE_telos_arena_DEFINED\n"
                          << "#define TELOS_TYPE_telos_arena_DEFINED\n"
                          << "typedef struct telos_arena { uint8_t* base; int64_t cap; int64_t offset; } telos_arena;\n"
                          << "#endif\n";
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
            case TypeKind::StackBuf:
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
                        defs_ << "#ifndef TELOS_TYPE_" << sname << "_DEFINED\n"
                              << "#define TELOS_TYPE_" << sname << "_DEFINED\n";
                        if (forward_declared_slices_.contains(sname)) {
                            defs_ << "struct " << sname << " { " << ptr_ty
                                  << " data; int64_t len; };\n";
                        } else {
                            defs_ << "typedef struct " << sname << " { " << ptr_ty
                                  << " data; int64_t len; } " << sname << ";\n";
                        }
                        defs_ << "#endif\n";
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
                        defs_ << "#ifndef TELOS_TYPE_" << sname << "_DEFINED\n"
                              << "#define TELOS_TYPE_" << sname << "_DEFINED\n";
                        if (forward_declared_mut_slices_.contains(sname)) {
                            defs_ << "struct " << sname << " { " << ptr_ty
                                  << " data; int64_t len; };\n";
                        } else {
                            defs_ << "typedef struct " << sname << " { " << ptr_ty
                                  << " data; int64_t len; } " << sname << ";\n";
                        }
                        defs_ << "#endif\n";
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
                        defs_ << "#ifndef TELOS_TYPE_" << bname << "_DEFINED\n"
                              << "#define TELOS_TYPE_" << bname << "_DEFINED\n";
                        if (forward_declared_bufs_.contains(bname)) {
                            defs_ << "struct " << bname << " { " << ptr_ty
                                  << " data; int64_t len; };\n";
                        } else {
                            defs_ << "typedef struct " << bname << " { " << ptr_ty
                                  << " data; int64_t len; } " << bname << ";\n";
                        }
                        defs_ << "#endif\n";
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
                        defs_ << "#ifndef TELOS_TYPE_" << rname << "_DEFINED\n"
                              << "#define TELOS_TYPE_" << rname << "_DEFINED\n";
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
                        defs_ << "#endif\n";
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
            if (sd.align_bytes > 0) {
                defs_ << " TELOS_ALIGNAS(" << sd.align_bytes << ")";
            }
            defs_ << " uint8_t _telos_empty;";
        } else {
            for (size_t i = 0; i < sd.fields.size(); ++i) {
                const auto& f = sd.fields[i];
                uint32_t field_align = f.align_bytes;
                if (i == 0 && sd.align_bytes > field_align) {
                    field_align = sd.align_bytes;
                }
                defs_ << " ";
                if (field_align > 0) {
                    defs_ << "TELOS_ALIGNAS(" << field_align << ") ";
                }
                const TelosType& uf = unwrap_own(f.type);
                if (uf.kind == TypeKind::StackBuf && uf.elem) {
                    defs_ << c_type_name(*uf.elem, /*elaborated_agg=*/true) << " "
                          << sanitize_ident_for_c(f.name) << "[" << uf.array_len << "];";
                } else {
                    defs_ << c_type_name(f.type, /*elaborated_agg=*/true) << " "
                          << sanitize_ident_for_c(f.name) << ";";
                }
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
    std::string include_guard_;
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

std::string sanitize_c_ident_part(std::string_view s, bool uppercase) {
    std::string out;
    out.reserve(s.size() + 2);
    for (unsigned char c : s) {
        if (std::isalnum(c)) {
            out.push_back(uppercase ? static_cast<char>(std::toupper(c)) : static_cast<char>(c));
        } else {
            out.push_back('_');
        }
    }
    if (out.empty()) {
        return uppercase ? "WORKSPACE" : "mod";
    }
    if (std::isdigit(static_cast<unsigned char>(out.front()))) {
        out.insert(0, uppercase ? "M_" : "m_");
    }
    return out;
}

std::string make_workspace_include_guard(const VerifiedWorkspace& ws) {
    std::string raw = "TELOS_WS_";
    const auto& mods = ws.ordered_modules();
    if (mods.empty()) {
        raw += "WORKSPACE";
    } else {
        for (size_t i = 0; i < mods.size(); ++i) {
            if (i > 0) {
                raw.push_back('_');
            }
            raw += sanitize_c_ident_part(mods[i].module().module_name, /*uppercase=*/true);
        }
    }
    // Collapse consecutive underscores to avoid reserved `__` identifiers in C/C++.
    std::string guard;
    guard.reserve(std::min<size_t>(raw.size(), 72) + 2);
    for (char c : raw) {
        if (c == '_' && !guard.empty() && guard.back() == '_') {
            continue;
        }
        guard.push_back(c);
        if (guard.size() >= 72) {
            break;
        }
    }
    while (!guard.empty() && guard.back() == '_') {
        guard.pop_back();
    }
    if (guard.empty()) {
        guard = "TELOS_WS";
    }
    guard += "_H";
    return guard;
}

std::string resolve_to_canonical_type_key(const std::string& type_name,
                                          const std::string& owner_mod_name,
                                          const ImportedSymbolTable* imports) {
    if (type_name.find("::") != std::string::npos) {
        if (imports != nullptr) {
            if (auto resolved = imports->resolve_canonical_type_key(type_name, owner_mod_name);
                resolved.has_value()) {
                return *resolved;
            }
        }
        return type_name;
    }
    return owner_mod_name + "::" + type_name;
}

TelosType canonicalize_ws_type(const TelosType& t,
                               const std::string& owner_mod_name,
                               const ImportedSymbolTable* imports,
                               uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return t;
    }
    TelosType out = t;
    if (out.kind == TypeKind::Struct || out.kind == TypeKind::Enum) {
        out.name = resolve_to_canonical_type_key(out.name, owner_mod_name, imports);
    }
    if (out.elem) {
        out.elem = std::make_unique<TelosType>(
            canonicalize_ws_type(*out.elem, owner_mod_name, imports, depth + 1));
    }
    if (out.err_type) {
        out.err_type = std::make_unique<TelosType>(
            canonicalize_ws_type(*out.err_type, owner_mod_name, imports, depth + 1));
    }
    for (auto& p : out.fn_params) {
        p = canonicalize_ws_type(p, owner_mod_name, imports, depth + 1);
    }
    return out;
}

void collect_referenced_canonical_types(
    const TelosType& t,
    const std::unordered_map<std::string, StructDecl>& all_structs,
    const std::unordered_map<std::string, EnumDecl>& all_enums,
    std::unordered_set<std::string>& needed_structs,
    std::unordered_set<std::string>& needed_enums,
    uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return;
    }
    if (t.kind == TypeKind::Struct) {
        if (needed_structs.insert(t.name).second) {
            if (auto it = all_structs.find(t.name); it != all_structs.end()) {
                for (const auto& f : it->second.fields) {
                    collect_referenced_canonical_types(
                        f.type, all_structs, all_enums, needed_structs, needed_enums, depth + 1);
                }
            }
        }
    } else if (t.kind == TypeKind::Enum) {
        if (needed_enums.insert(t.name).second) {
            if (auto it = all_enums.find(t.name); it != all_enums.end()) {
                for (const auto& v : it->second.variants) {
                    if (v.payload.has_value()) {
                        collect_referenced_canonical_types(
                            *v.payload, all_structs, all_enums, needed_structs, needed_enums,
                            depth + 1);
                    }
                }
            }
        }
    }
    if (t.elem) {
        collect_referenced_canonical_types(
            *t.elem, all_structs, all_enums, needed_structs, needed_enums, depth + 1);
    }
    if (t.err_type) {
        collect_referenced_canonical_types(
            *t.err_type, all_structs, all_enums, needed_structs, needed_enums, depth + 1);
    }
    for (const auto& p : t.fn_params) {
        collect_referenced_canonical_types(
            p, all_structs, all_enums, needed_structs, needed_enums, depth + 1);
    }
}

TelosType rewrite_canonical_to_c_names(const TelosType& t,
                                       const std::unordered_map<std::string, std::string>& c_names,
                                       uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return t;
    }
    TelosType out = t;
    if (out.kind == TypeKind::Struct || out.kind == TypeKind::Enum) {
        if (auto it = c_names.find(out.name); it != c_names.end()) {
            out.name = it->second;
        } else if (const auto q = split_qualified_name(out.name); q.has_value()) {
            out.name = sanitize_c_ident_part(q->alias, false) + "_" +
                       sanitize_c_ident_part(q->local, false);
        }
    }
    if (out.elem) {
        out.elem =
            std::make_unique<TelosType>(rewrite_canonical_to_c_names(*out.elem, c_names, depth + 1));
    }
    if (out.err_type) {
        out.err_type = std::make_unique<TelosType>(
            rewrite_canonical_to_c_names(*out.err_type, c_names, depth + 1));
    }
    for (auto& p : out.fn_params) {
        p = rewrite_canonical_to_c_names(p, c_names, depth + 1);
    }
    return out;
}

}  // namespace

std::string emit_c_header_for_module(const TelosModule& mod) {
    CHeaderEmitter emitter(mod);
    return emitter.emit();
}

std::string emit_c_header_for_workspace(const VerifiedWorkspace& ws) {
    struct CanonStructItem {
        std::string canon_key;
        std::string owner_mod;
        std::string local_name;
    };
    struct CanonEnumItem {
        std::string canon_key;
        std::string owner_mod;
        std::string local_name;
    };

    std::vector<CanonStructItem> struct_order;
    std::vector<CanonEnumItem> enum_order;
    std::unordered_map<std::string, StructDecl> all_structs;
    std::unordered_map<std::string, EnumDecl> all_enums;
    std::unordered_set<std::string> needed_structs;
    std::unordered_set<std::string> needed_enums;
    std::vector<FuncDecl> exported_fns;

    // 1. Gather all structs, enums, and export_c functions across modules in topological order
    //    with canonical "owner_module::local_name" type keys.
    for (const auto& vm : ws.ordered_modules()) {
        const TelosModule& mod = vm.module();
        const auto imp_it = ws.import_tables().find(mod.module_name);
        const ImportedSymbolTable* imports =
            (imp_it == ws.import_tables().end()) ? nullptr : &imp_it->second;

        for (const auto& sd : mod.structs) {
            const std::string key = mod.module_name + "::" + sd.name;
            StructDecl canon = sd;
            for (auto& f : canon.fields) {
                f.type = canonicalize_ws_type(f.type, mod.module_name, imports);
            }
            if (all_structs.emplace(key, std::move(canon)).second) {
                struct_order.push_back(CanonStructItem{key, mod.module_name, sd.name});
            }
        }
        for (const auto& ed : mod.enums) {
            const std::string key = mod.module_name + "::" + ed.name;
            EnumDecl canon = ed;
            for (auto& v : canon.variants) {
                if (v.payload.has_value()) {
                    v.payload = canonicalize_ws_type(*v.payload, mod.module_name, imports);
                }
            }
            if (all_enums.emplace(key, std::move(canon)).second) {
                enum_order.push_back(CanonEnumItem{key, mod.module_name, ed.name});
            }
        }
        for (const auto& fn : mod.functions) {
            if (!fn.export_c || fn.name == "main") {
                continue;
            }
            FuncDecl canon_fn;
            canon_fn.id = mod.module_name + "::" + fn.id;
            canon_fn.name = fn.name;
            canon_fn.export_c = true;
            canon_fn.ret_type = canonicalize_ws_type(fn.ret_type, mod.module_name, imports);
            canon_fn.params.reserve(fn.params.size());
            for (const auto& p : fn.params) {
                canon_fn.params.push_back(
                    ParamDecl{p.name, canonicalize_ws_type(p.type, mod.module_name, imports)});
            }
            exported_fns.push_back(std::move(canon_fn));
        }
    }

    // 2. Seed emitted types from all Public structs/enums and all export_c signatures.
    for (const auto& item : struct_order) {
        const auto& sd = all_structs.at(item.canon_key);
        if (sd.visibility == Visibility::Public) {
            collect_referenced_canonical_types(
                TelosType::make_struct(item.canon_key),
                all_structs,
                all_enums,
                needed_structs,
                needed_enums);
        }
    }
    for (const auto& item : enum_order) {
        const auto& ed = all_enums.at(item.canon_key);
        if (ed.visibility == Visibility::Public) {
            collect_referenced_canonical_types(
                TelosType::make_enum(item.canon_key),
                all_structs,
                all_enums,
                needed_structs,
                needed_enums);
        }
    }
    for (const auto& fn : exported_fns) {
        collect_referenced_canonical_types(
            fn.ret_type, all_structs, all_enums, needed_structs, needed_enums);
        for (const auto& p : fn.params) {
            collect_referenced_canonical_types(
                p.type, all_structs, all_enums, needed_structs, needed_enums);
        }
    }

    // 3. Assign collision-free C typedef names (preserving clean local names when unique).
    std::unordered_map<std::string, size_t> local_name_counts;
    for (const auto& item : struct_order) {
        if (needed_structs.contains(item.canon_key)) {
            ++local_name_counts[item.local_name];
        }
    }
    for (const auto& item : enum_order) {
        if (needed_enums.contains(item.canon_key)) {
            ++local_name_counts[item.local_name];
        }
    }

    std::unordered_map<std::string, std::string> canon_to_c_name;
    std::unordered_set<std::string> used_c_names;
    auto assign_c_name = [&](const std::string& canon_key,
                             const std::string& owner_mod,
                             const std::string& local_name) {
        std::string candidate = (local_name_counts[local_name] == 1)
                                    ? sanitize_ident_for_c(local_name)
                                    : (sanitize_c_ident_part(owner_mod, false) + "_" + local_name);
        while (!used_c_names.insert(candidate).second) {
            candidate.push_back('_');
        }
        canon_to_c_name.emplace(canon_key, std::move(candidate));
    };

    for (const auto& item : struct_order) {
        if (needed_structs.contains(item.canon_key)) {
            assign_c_name(item.canon_key, item.owner_mod, item.local_name);
        }
    }
    for (const auto& item : enum_order) {
        if (needed_enums.contains(item.canon_key)) {
            assign_c_name(item.canon_key, item.owner_mod, item.local_name);
        }
    }

    // 4. Construct deduplicated canonical TelosModule and emit with single include guard.
    TelosModule merged;
    merged.ir_version = 5;
    merged.module_name = "workspace";

    for (const auto& item : struct_order) {
        if (!needed_structs.contains(item.canon_key)) {
            continue;
        }
        StructDecl sd = all_structs.at(item.canon_key);
        sd.name = canon_to_c_name.at(item.canon_key);
        for (auto& f : sd.fields) {
            f.type = rewrite_canonical_to_c_names(f.type, canon_to_c_name);
        }
        merged.structs.push_back(std::move(sd));
    }
    for (const auto& item : enum_order) {
        if (!needed_enums.contains(item.canon_key)) {
            continue;
        }
        EnumDecl ed = all_enums.at(item.canon_key);
        ed.name = canon_to_c_name.at(item.canon_key);
        for (auto& v : ed.variants) {
            if (v.payload.has_value()) {
                v.payload = rewrite_canonical_to_c_names(*v.payload, canon_to_c_name);
            }
        }
        merged.enums.push_back(std::move(ed));
    }
    auto same_c_fn_sig = [](const FuncDecl& a, const FuncDecl& b) -> bool {
        if (a.ret_type != b.ret_type || a.params.size() != b.params.size()) {
            return false;
        }
        for (size_t i = 0; i < a.params.size(); ++i) {
            if (a.params[i].type != b.params[i].type) {
                return false;
            }
        }
        return true;
    };

    std::unordered_map<std::string, size_t> seen_export_c_idx;
    std::vector<std::string> conflicting_exports;
    for (auto& fn : exported_fns) {
        fn.ret_type = rewrite_canonical_to_c_names(fn.ret_type, canon_to_c_name);
        for (auto& p : fn.params) {
            p.type = rewrite_canonical_to_c_names(p.type, canon_to_c_name);
        }
        if (const auto it = seen_export_c_idx.find(fn.name); it != seen_export_c_idx.end()) {
            if (!same_c_fn_sig(merged.functions[it->second], fn)) {
                conflicting_exports.push_back(fn.name);
            }
            continue;
        }
        seen_export_c_idx.emplace(fn.name, merged.functions.size());
        merged.functions.push_back(std::move(fn));
    }

    const std::string guard = make_workspace_include_guard(ws);
    if (!conflicting_exports.empty()) {
        std::ostringstream err_hdr;
        err_hdr << "#ifndef " << guard << "\n"
                << "#define " << guard << "\n";
        for (const auto& cname : conflicting_exports) {
            err_hdr << "#error \"Conflicting export_c declaration for '" << cname
                    << "' across workspace modules\"\n";
        }
        err_hdr << "#endif /* " << guard << " */\n";
        return err_hdr.str();
    }

    CHeaderEmitter emitter(merged, guard);
    return emitter.emit();
}

}  // namespace telos::codegen_detail
