#include "llvm_codegen_internal.hpp"

#include <llvm/ADT/APFloat.h>
#include <llvm/ADT/APInt.h>
#include <llvm/ADT/APSInt.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Type.h>

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos::codegen_detail {

bool type_contains_pointer(const TelosType& t,
                           const std::unordered_map<std::string, const StructDecl*>& structs,
                           const std::unordered_map<std::string, const EnumDecl*>& enums,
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
        case TypeKind::U32:
        case TypeKind::U64:
        case TypeKind::F32:
        case TypeKind::F64:
            return false;
        case TypeKind::StrZ:
        case TypeKind::Slice:
        case TypeKind::MutSlice:
        case TypeKind::Box:
        case TypeKind::Buf:
        case TypeKind::Arena:
        case TypeKind::Mutex:
        case TypeKind::CondVar:
        case TypeKind::RwLock:
        case TypeKind::Arc:
        case TypeKind::Vec:
        case TypeKind::FnPtr:
        case TypeKind::Atomic:
        case TypeKind::ThreadHandle:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::Handle:
        case TypeKind::TypeParam:
        case TypeKind::TypeApp:
            return true;
        case TypeKind::Own:
        case TypeKind::StackBuf:
            return t.elem != nullptr && type_contains_pointer(*t.elem, structs, enums, depth + 1);
        case TypeKind::Struct: {
            auto it = structs.find(t.name);
            if (it == structs.end()) {
                return true;
            }
            for (const auto& f : it->second->fields) {
                if (type_contains_pointer(f.type, structs, enums, depth + 1)) {
                    return true;
                }
            }
            return false;
        }
        case TypeKind::Enum: {
            auto it = enums.find(t.name);
            if (it == enums.end()) {
                return true;
            }
            for (const auto& v : it->second->variants) {
                if (v.payload.has_value() &&
                    type_contains_pointer(*v.payload, structs, enums, depth + 1)) {
                    return true;
                }
            }
            return false;
        }
        case TypeKind::Result:
            return (t.elem != nullptr && type_contains_pointer(*t.elem, structs, enums, depth + 1)) ||
                   (t.err_type != nullptr &&
                    type_contains_pointer(*t.err_type, structs, enums, depth + 1));
    }
    return true;
}

bool type_needs_drop_impl(const TelosType& t,
                          const std::unordered_map<std::string, const StructDecl*>& structs,
                          const std::unordered_map<std::string, const EnumDecl*>& enums,
                          std::unordered_set<std::string>& visited) {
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
        case TypeKind::Slice:
        case TypeKind::MutSlice:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::Atomic:
        case TypeKind::ThreadHandle:
        case TypeKind::StackBuf:
        case TypeKind::FnPtr:
        case TypeKind::CondVar:
        case TypeKind::TypeParam:
        case TypeKind::TypeApp:
            return false;
        case TypeKind::Box:
        case TypeKind::Buf:
        case TypeKind::Arena:
        case TypeKind::Mutex:
        case TypeKind::RwLock:
        case TypeKind::Arc:
        case TypeKind::Vec:
            return true;
        case TypeKind::Own:
            return t.elem != nullptr &&
                   type_needs_drop_impl(*t.elem, structs, enums, visited);
        case TypeKind::Result:
            return (t.elem != nullptr &&
                    type_needs_drop_impl(*t.elem, structs, enums, visited)) ||
                   (t.err_type != nullptr &&
                    type_needs_drop_impl(*t.err_type, structs, enums, visited));
        case TypeKind::Struct: {
            if (!visited.insert("S:" + t.name).second) {
                return false;
            }
            auto it = structs.find(t.name);
            bool res = false;
            if (it != structs.end()) {
                for (const auto& f : it->second->fields) {
                    if (type_needs_drop_impl(f.type, structs, enums, visited)) {
                        res = true;
                        break;
                    }
                }
            }
            visited.erase("S:" + t.name);
            return res;
        }
        case TypeKind::Enum: {
            if (!visited.insert("E:" + t.name).second) {
                return false;
            }
            auto it = enums.find(t.name);
            bool res = false;
            if (it != enums.end()) {
                for (const auto& v : it->second->variants) {
                    if (v.payload.has_value() &&
                        type_needs_drop_impl(*v.payload, structs, enums, visited)) {
                        res = true;
                        break;
                    }
                }
            }
            visited.erase("E:" + t.name);
            return res;
        }
    }
    return false;
}

bool type_contains_mutable_or_drop(const TelosType& t,
                                   const std::unordered_map<std::string, const StructDecl*>& structs,
                                   const std::unordered_map<std::string, const EnumDecl*>& enums) {
    const TelosType& u = unwrap_own(t);
    if (u.kind == TypeKind::MutRef || u.kind == TypeKind::MutSlice ||
        u.kind == TypeKind::Mutex || u.kind == TypeKind::Atomic ||
        u.kind == TypeKind::CondVar || u.kind == TypeKind::RwLock ||
        u.kind == TypeKind::Arc) {
        return true;
    }
    std::unordered_set<std::string> visited;
    return type_needs_drop_impl(t, structs, enums, visited);
}

namespace {

bool type_contains_interior_mutability_impl(
    const TelosType& t,
    const std::unordered_map<std::string, const StructDecl*>& structs,
    const std::unordered_map<std::string, const EnumDecl*>& enums,
    std::unordered_set<std::string>& visited) {
    switch (t.kind) {
        case TypeKind::Mutex:
        case TypeKind::Atomic:
        case TypeKind::CondVar:
        case TypeKind::RwLock:
        case TypeKind::Arc:
            return true;
        case TypeKind::Own:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::Box:
        case TypeKind::Buf:
        case TypeKind::Vec:
        case TypeKind::StackBuf:
        case TypeKind::Slice:
        case TypeKind::MutSlice:
            return t.elem != nullptr &&
                   type_contains_interior_mutability_impl(*t.elem, structs, enums, visited);
        case TypeKind::Result:
            return (t.elem != nullptr &&
                    type_contains_interior_mutability_impl(*t.elem, structs, enums, visited)) ||
                   (t.err_type != nullptr &&
                    type_contains_interior_mutability_impl(*t.err_type, structs, enums, visited));
        case TypeKind::Struct: {
            if (!visited.insert("S:" + t.name).second) {
                return false;
            }
            auto it = structs.find(t.name);
            bool res = true;  // fail closed on unknown struct
            if (it != structs.end()) {
                res = false;
                for (const auto& f : it->second->fields) {
                    if (type_contains_interior_mutability_impl(f.type, structs, enums, visited)) {
                        res = true;
                        break;
                    }
                }
            }
            visited.erase("S:" + t.name);
            return res;
        }
        case TypeKind::Enum: {
            if (!visited.insert("E:" + t.name).second) {
                return false;
            }
            auto it = enums.find(t.name);
            bool res = true;  // fail closed on unknown enum
            if (it != enums.end()) {
                res = false;
                for (const auto& v : it->second->variants) {
                    if (v.payload.has_value() &&
                        type_contains_interior_mutability_impl(
                            *v.payload, structs, enums, visited)) {
                        res = true;
                        break;
                    }
                }
            }
            visited.erase("E:" + t.name);
            return res;
        }
        default:
            return false;
    }
}

}  // namespace

bool type_contains_interior_mutability(
    const TelosType& t,
    const std::unordered_map<std::string, const StructDecl*>& structs,
    const std::unordered_map<std::string, const EnumDecl*>& enums) {
    std::unordered_set<std::string> visited;
    return type_contains_interior_mutability_impl(t, structs, enums, visited);
}

llvm::AtomicOrdering to_llvm_ordering(MemoryOrder ord) noexcept {
    switch (ord) {
        case MemoryOrder::Relaxed:
            return llvm::AtomicOrdering::Monotonic;
        case MemoryOrder::Acquire:
            return llvm::AtomicOrdering::Acquire;
        case MemoryOrder::Release:
            return llvm::AtomicOrdering::Release;
        case MemoryOrder::AcqRel:
            return llvm::AtomicOrdering::AcquireRelease;
        case MemoryOrder::SeqCst:
            return llvm::AtomicOrdering::SequentiallyConsistent;
    }
    return llvm::AtomicOrdering::SequentiallyConsistent;
}

std::string ModuleLowerer::canonical_struct_key(const std::string& name) const {
    if (auto it = struct_alias_to_canon_.find(name); it != struct_alias_to_canon_.end()) {
        return it->second;
    }
    return name;
}

std::string ModuleLowerer::canonical_enum_key(const std::string& name) const {
    if (auto it = enum_alias_to_canon_.find(name); it != enum_alias_to_canon_.end()) {
        return it->second;
    }
    return name;
}

TelosType ModuleLowerer::canonicalize_type(const TelosType& t, uint32_t depth) const {
    if (depth > kMaxTypeDepth ||
        (struct_alias_to_canon_.empty() && enum_alias_to_canon_.empty())) {
        return t;
    }
    TelosType out = t;
    if (out.kind == TypeKind::Struct) {
        out.name = canonical_struct_key(out.name);
    } else if (out.kind == TypeKind::Enum) {
        out.name = canonical_enum_key(out.name);
    }
    if (out.elem) {
        out.elem = std::make_unique<TelosType>(canonicalize_type(*out.elem, depth + 1));
    }
    if (out.err_type) {
        out.err_type = std::make_unique<TelosType>(canonicalize_type(*out.err_type, depth + 1));
    }
    for (auto& p : out.fn_params) {
        p = canonicalize_type(p, depth + 1);
    }
    return out;
}

llvm::StructType* ModuleLowerer::build_tagged_union_type(const std::string& llvm_name,
                                          const std::vector<llvm::Type*>& payload_tys) {
    llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
    if (payload_tys.empty()) {
        // Unit-only enum: matches C `typedef struct { int32_t tag; } Name;`
        return llvm::StructType::create(ctx_, {i32_ty}, llvm_name);
    }

    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
    uint64_t max_size = 1;
    uint64_t max_align = 1;
    for (llvm::Type* pty : payload_tys) {
        if (pty == nullptr || pty->isVoidTy()) {
            continue;
        }
        max_size = std::max<uint64_t>(max_size, dl.getTypeAllocSize(pty));
        max_align = std::max<uint64_t>(max_align, dl.getABITypeAlign(pty).value());
    }

    llvm::Type* storage_elem = nullptr;
    uint64_t elem_size = 1;
    if (max_align >= 8) {
        storage_elem = llvm::Type::getInt64Ty(ctx_);
        elem_size = 8;
    } else if (max_align == 4) {
        storage_elem = llvm::Type::getInt32Ty(ctx_);
        elem_size = 4;
    } else if (max_align == 2) {
        storage_elem = llvm::Type::getInt16Ty(ctx_);
        elem_size = 2;
    } else {
        storage_elem = llvm::Type::getInt8Ty(ctx_);
        elem_size = 1;
    }
    const uint64_t count = std::max<uint64_t>(1, (max_size + elem_size - 1) / elem_size);
    llvm::Type* payload_arr = llvm::ArrayType::get(storage_elem, count);
    return llvm::StructType::create(ctx_, {i32_ty, payload_arr}, llvm_name);
}

unsigned ModuleLowerer::struct_field_llvm_index(const std::string& struct_name,
                                                size_t ast_field_idx) const {
    const std::string key = canonical_struct_key(struct_name);
    if (auto it = struct_field_llvm_indices_.find(key);
        it != struct_field_llvm_indices_.end() && ast_field_idx < it->second.size()) {
        return it->second[ast_field_idx];
    }
    return static_cast<unsigned>(ast_field_idx);
}

uint64_t ModuleLowerer::effective_type_align(const TelosType& t, uint32_t depth) {
    if (depth > kMaxTypeDepth) {
        return 1;
    }
    const TelosType& u = unwrap_own(t);
    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
    switch (u.kind) {
        case TypeKind::Void:
            return 1;
        case TypeKind::Struct: {
            const std::string key = canonical_struct_key(u.name);
            if (auto it = struct_effective_align_.find(key); it != struct_effective_align_.end()) {
                return it->second;
            }
            llvm::StructType* sty = lower_struct_type(u.name, depth);
            if (auto it = struct_effective_align_.find(key); it != struct_effective_align_.end()) {
                return it->second;
            }
            return (sty != nullptr) ? dl.getABITypeAlign(sty).value() : 1u;
        }
        case TypeKind::StackBuf:
            return u.elem ? effective_type_align(*u.elem, depth + 1) : 1u;
        case TypeKind::Mutex:
        case TypeKind::RwLock: {
            uint64_t al = 8u;
            if (u.elem) {
                al = std::max<uint64_t>(al, effective_type_align(*u.elem, depth + 1));
            }
            return al;
        }
        case TypeKind::CondVar:
            return 8u;
        case TypeKind::Atomic: {
            llvm::Type* mty = lower_mem_type(u, depth);
            return (mty != nullptr && !mty->isVoidTy())
                       ? std::max<uint64_t>(1u, dl.getTypeAllocSize(mty))
                       : 1u;
        }
        default: {
            llvm::Type* mty = lower_mem_type(u, depth);
            if (mty == nullptr || mty->isVoidTy()) {
                return 1u;
            }
            return dl.getABITypeAlign(mty).value();
        }
    }
}

llvm::StructType* ModuleLowerer::lower_struct_type(const std::string& name, uint32_t depth) {
    const std::string key = canonical_struct_key(name);
    if (auto it = struct_types_.find(key); it != struct_types_.end()) {
        return it->second;
    }
    if (depth > kMaxTypeDepth) {
        set_error("Struct type nesting exceeds kMaxTypeDepth: " + name);
        return nullptr;
    }
    auto decl_it = struct_decls_.find(key);
    if (decl_it == struct_decls_.end()) {
        decl_it = struct_decls_.find(name);
    }
    if (decl_it == struct_decls_.end()) {
        set_error("Unknown struct type during LLVM lowering: " + name);
        return nullptr;
    }
    const StructDecl& sd = *decl_it->second;
    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
    std::vector<llvm::Type*> field_tys;
    std::vector<uint64_t> field_eff_aligns;
    uint64_t struct_align = std::max<uint64_t>(1u, static_cast<uint64_t>(sd.align_bytes));
    bool needs_explicit_layout = (sd.align_bytes > 0);

    if (sd.fields.empty()) {
        field_tys.push_back(llvm::Type::getInt8Ty(ctx_));
    } else {
        field_tys.reserve(sd.fields.size());
        field_eff_aligns.reserve(sd.fields.size());
        for (const auto& f : sd.fields) {
            llvm::Type* fty = lower_mem_type(f.type, depth + 1);
            if (fty == nullptr) {
                return nullptr;
            }
            const uint64_t nat_align = dl.getABITypeAlign(fty).value();
            const uint64_t type_align = effective_type_align(f.type, depth + 1);
            const uint64_t eff_align = std::max<uint64_t>(
                {nat_align, type_align, static_cast<uint64_t>(f.align_bytes)});
            if (f.align_bytes > 0 || eff_align > nat_align) {
                needs_explicit_layout = true;
            }
            struct_align = std::max<uint64_t>(struct_align, eff_align);
            field_tys.push_back(fty);
            field_eff_aligns.push_back(eff_align);
        }
    }

    if (!needs_explicit_layout) {
        auto* sty = llvm::StructType::create(ctx_, field_tys, "struct." + key);
        std::vector<unsigned> indices;
        indices.reserve(sd.fields.size());
        for (size_t i = 0; i < sd.fields.size(); ++i) {
            indices.push_back(static_cast<unsigned>(i));
        }
        struct_types_.emplace(key, sty);
        struct_field_llvm_indices_.emplace(key, std::move(indices));
        struct_effective_align_.emplace(key, dl.getABITypeAlign(sty).value());
        return sty;
    }

    // Over-aligned struct or field: emit a packed LLVM struct with explicit `[K x i8]`
    // inter-field and tail padding matching C11 `_Alignas(N)` layout byte-for-byte.
    llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
    std::vector<llvm::Type*> packed_elems;
    std::vector<unsigned> indices;
    uint64_t offset = 0;
    if (sd.fields.empty()) {
        packed_elems.push_back(i8_ty);
        offset = 1;
    } else {
        indices.reserve(sd.fields.size());
        for (size_t i = 0; i < sd.fields.size(); ++i) {
            const uint64_t align_i = field_eff_aligns[i];
            const uint64_t aligned_off = (offset + align_i - 1) & ~(align_i - 1);
            if (aligned_off > offset) {
                packed_elems.push_back(llvm::ArrayType::get(i8_ty, aligned_off - offset));
                offset = aligned_off;
            }
            indices.push_back(static_cast<unsigned>(packed_elems.size()));
            packed_elems.push_back(field_tys[i]);
            offset += dl.getTypeAllocSize(field_tys[i]);
        }
    }
    const uint64_t tail_aligned = (offset + struct_align - 1) & ~(struct_align - 1);
    if (tail_aligned > offset) {
        packed_elems.push_back(llvm::ArrayType::get(i8_ty, tail_aligned - offset));
    }
    auto* sty = llvm::StructType::create(ctx_, packed_elems, "struct." + key, /*isPacked=*/true);
    struct_types_.emplace(key, sty);
    struct_field_llvm_indices_.emplace(key, std::move(indices));
    struct_effective_align_.emplace(key, struct_align);
    return sty;
}

llvm::StructType* ModuleLowerer::lower_enum_type(const std::string& name, uint32_t depth) {
    const std::string key = canonical_enum_key(name);
    if (auto it = enum_types_.find(key); it != enum_types_.end()) {
        return it->second;
    }
    if (depth > kMaxTypeDepth) {
        set_error("Enum type nesting exceeds kMaxTypeDepth: " + name);
        return nullptr;
    }
    auto decl_it = enum_decls_.find(key);
    if (decl_it == enum_decls_.end()) {
        decl_it = enum_decls_.find(name);
    }
    if (decl_it == enum_decls_.end()) {
        set_error("Unknown enum type during LLVM lowering: " + name);
        return nullptr;
    }
    const EnumDecl& ed = *decl_it->second;
    std::vector<llvm::Type*> payload_tys;
    for (const auto& v : ed.variants) {
        if (v.payload.has_value()) {
            llvm::Type* pty = lower_mem_type(*v.payload, depth + 1);
            if (pty == nullptr) {
                return nullptr;
            }
            payload_tys.push_back(pty);
        }
    }
    auto* ety = build_tagged_union_type("enum." + key, payload_tys);
    enum_types_.emplace(key, ety);
    return ety;
}

llvm::StructType* ModuleLowerer::lower_result_type(const TelosType& ok_t,
                                    const TelosType& err_t,
                                    uint32_t depth) {
    const std::string key = "telos.result." +
                            mangle_type_injective(canonicalize_type(ok_t)) + "_" +
                            mangle_type_injective(canonicalize_type(err_t));
    if (auto it = result_types_.find(key); it != result_types_.end()) {
        return it->second;
    }
    if (depth > kMaxTypeDepth) {
        set_error("Result type nesting exceeds kMaxTypeDepth");
        return nullptr;
    }
    llvm::Type* ok_ty = lower_mem_type(ok_t, depth + 1);
    llvm::Type* err_ty = lower_mem_type(err_t, depth + 1);
    if (ok_ty == nullptr || err_ty == nullptr) {
        return nullptr;
    }
    std::vector<llvm::Type*> payload_tys;
    if (!ok_ty->isVoidTy()) payload_tys.push_back(ok_ty);
    if (!err_ty->isVoidTy()) payload_tys.push_back(err_ty);
    auto* rty = build_tagged_union_type(key, payload_tys);
    result_types_.emplace(key, rty);
    return rty;
}

llvm::StructType* ModuleLowerer::lower_slice_type(const TelosType& elem_t) {
    const std::string key = "telos.slice." + mangle_type_injective(canonicalize_type(elem_t));
    if (auto it = slice_types_.find(key); it != slice_types_.end()) {
        return it->second;
    }
    // Opaque ptr + i64 len (16 bytes on x86-64, matching `{ const T* data; int64_t len; }`)
    auto* sty = llvm::StructType::create(
        ctx_,
        {llvm::PointerType::getUnqual(ctx_), llvm::Type::getInt64Ty(ctx_)},
        key);
    slice_types_.emplace(key, sty);
    return sty;
}

llvm::StructType* ModuleLowerer::lower_mut_slice_type(const TelosType& elem_t) {
    const std::string key = "telos.mut_slice." + mangle_type_injective(canonicalize_type(elem_t));
    if (auto it = slice_types_.find(key); it != slice_types_.end()) {
        return it->second;
    }
    auto* sty = llvm::StructType::create(
        ctx_,
        {llvm::PointerType::getUnqual(ctx_), llvm::Type::getInt64Ty(ctx_)},
        key);
    slice_types_.emplace(key, sty);
    return sty;
}

llvm::StructType* ModuleLowerer::lower_buf_type(const TelosType& elem_t) {
    const std::string key = "telos.buf." + mangle_type_injective(canonicalize_type(elem_t));
    if (auto it = slice_types_.find(key); it != slice_types_.end()) {
        return it->second;
    }
    auto* sty = llvm::StructType::create(
        ctx_,
        {llvm::PointerType::getUnqual(ctx_), llvm::Type::getInt64Ty(ctx_)},
        key);
    slice_types_.emplace(key, sty);
    return sty;
}

llvm::StructType* ModuleLowerer::lower_vec_type(const TelosType& elem_t) {
    const std::string key = "telos.vec." + mangle_type_injective(canonicalize_type(elem_t));
    if (auto it = slice_types_.find(key); it != slice_types_.end()) {
        return it->second;
    }
    // { ptr data, i64 len, i64 cap } (24 bytes, align 8)
    auto* sty = llvm::StructType::create(
        ctx_,
        {llvm::PointerType::getUnqual(ctx_),
         llvm::Type::getInt64Ty(ctx_),
         llvm::Type::getInt64Ty(ctx_)},
        key);
    slice_types_.emplace(key, sty);
    return sty;
}

llvm::StructType* ModuleLowerer::lower_arena_type() {
    if (arena_type_ != nullptr) {
        return arena_type_;
    }
    // { uint8_t* base; int64_t cap; int64_t offset; } (24 bytes, align 8)
    arena_type_ = llvm::StructType::create(
        ctx_,
        {llvm::PointerType::getUnqual(ctx_),
         llvm::Type::getInt64Ty(ctx_),
         llvm::Type::getInt64Ty(ctx_)},
        "telos.arena");
    return arena_type_;
}

llvm::StructType* ModuleLowerer::lower_mutex_type(const TelosType& elem_t, uint32_t depth) {
    if (!require_x86_64_linux("Mutex<T>")) {
        return nullptr;
    }
    const std::string key = "telos.mutex." + mangle_type_injective(canonicalize_type(elem_t));
    if (auto it = mutex_types_.find(key); it != mutex_types_.end()) {
        return it->second;
    }
    if (depth > kMaxTypeDepth) {
        set_error("Mutex type nesting exceeds kMaxTypeDepth");
        return nullptr;
    }
    llvm::Type* elem_mem_ty = lower_mem_type(elem_t, depth + 1);
    if (elem_mem_ty == nullptr) {
        return nullptr;
    }
    // Linux x86-64 glibc: sizeof(pthread_mutex_t) = 40, alignof = 8,
    // PTHREAD_MUTEX_INITIALIZER is 100% all zeros -> [5 x i64].
    llvm::Type* mtx_storage_ty = llvm::ArrayType::get(llvm::Type::getInt64Ty(ctx_), 5);
    auto* mty = llvm::StructType::create(ctx_, {mtx_storage_ty, elem_mem_ty}, key);
    mutex_types_.emplace(key, mty);
    return mty;
}

llvm::ArrayType* ModuleLowerer::lower_condvar_type() {
    if (!require_x86_64_linux("CondVar")) {
        return nullptr;
    }
    // Linux x86-64 glibc: sizeof(pthread_cond_t) = 48, alignof = 8,
    // PTHREAD_COND_INITIALIZER is 100% all zeros -> [6 x i64].
    return llvm::ArrayType::get(llvm::Type::getInt64Ty(ctx_), 6);
}

llvm::StructType* ModuleLowerer::lower_rwlock_type(const TelosType& elem_t, uint32_t depth) {
    if (!require_x86_64_linux("RwLock<T>")) {
        return nullptr;
    }
    const std::string key = "telos.rwlock." + mangle_type_injective(canonicalize_type(elem_t));
    if (auto it = rwlock_types_.find(key); it != rwlock_types_.end()) {
        return it->second;
    }
    if (depth > kMaxTypeDepth) {
        set_error("RwLock type nesting exceeds kMaxTypeDepth");
        return nullptr;
    }
    llvm::Type* elem_mem_ty = lower_mem_type(elem_t, depth + 1);
    if (elem_mem_ty == nullptr) {
        return nullptr;
    }
    // Linux x86-64 glibc: sizeof(pthread_rwlock_t) = 56, alignof = 8,
    // PTHREAD_RWLOCK_INITIALIZER is 100% all zeros -> [7 x i64].
    llvm::Type* rw_storage_ty = llvm::ArrayType::get(llvm::Type::getInt64Ty(ctx_), 7);
    auto* rty = llvm::StructType::create(ctx_, {rw_storage_ty, elem_mem_ty}, key);
    rwlock_types_.emplace(key, rty);
    return rty;
}

ModuleLowerer::ArcCtrlLayout ModuleLowerer::lower_arc_ctrl_type(const TelosType& elem_t, uint32_t depth) {
    const std::string key = "telos.arc_ctrl." + mangle_type_injective(canonicalize_type(elem_t));
    if (auto it = arc_ctrl_types_.find(key); it != arc_ctrl_types_.end()) {
        return it->second;
    }
    if (depth > kMaxTypeDepth) {
        set_error("Arc type nesting exceeds kMaxTypeDepth");
        return {};
    }
    llvm::Type* elem_mem_ty = lower_mem_type(elem_t, depth + 1);
    if (elem_mem_ty == nullptr) {
        return {};
    }
    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
    llvm::Type* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
    const uint64_t eff_al = std::max<uint64_t>(8u, effective_type_align(elem_t, depth + 1));
    ArcCtrlLayout layout;
    layout.align = eff_al;
    // Header: { i64 strong_count, ptr drop_fn } = 16 bytes
    if (eff_al > 16u) {
        const uint64_t pad_bytes = eff_al - 16u;
        llvm::Type* pad_ty = llvm::ArrayType::get(i8_ty, pad_bytes);
        layout.ctrl_ty = llvm::StructType::create(
            ctx_, {i64_ty, ptr_ty, pad_ty, elem_mem_ty}, key, /*isPacked=*/true);
        layout.payload_idx = 3;
    } else {
        layout.ctrl_ty = llvm::StructType::create(ctx_, {i64_ty, ptr_ty, elem_mem_ty}, key);
        layout.payload_idx = 2;
    }
    arc_ctrl_types_.emplace(key, layout);
    return layout;
}

llvm::StructType* ModuleLowerer::lower_thread_handle_type(const TelosType& ret_t) {
    if (!require_x86_64_linux("ThreadHandle<R>")) {
        return nullptr;
    }
    const std::string key =
        "telos.thread_handle." + mangle_type_injective(canonicalize_type(ret_t));
    if (auto it = thread_handle_types_.find(key); it != thread_handle_types_.end()) {
        return it->second;
    }
    // Linux x86-64 glibc: sizeof(pthread_t) = 8 (`i64`) + caller stack packet pointer (`ptr`).
    auto* thty = llvm::StructType::create(
        ctx_,
        {llvm::Type::getInt64Ty(ctx_), llvm::PointerType::getUnqual(ctx_)},
        key);
    thread_handle_types_.emplace(key, thty);
    return thty;
}

// In-memory LLVM storage type: lowers `bool` as `i8` inside structs, enums, results,
// slices, allocas, and ref/mut_ref pointees to match C11 `sizeof(bool) == 1` (`i8`) ABI.
llvm::Type* ModuleLowerer::lower_mem_type(const TelosType& t, uint32_t depth) {
    if (depth > kMaxTypeDepth) {
        set_error("Type nesting depth exceeds kMaxTypeDepth in LLVM lowering");
        return nullptr;
    }
    switch (t.kind) {
        case TypeKind::Void:
            return llvm::Type::getVoidTy(ctx_);
        case TypeKind::Bool:
        case TypeKind::U8:
            return llvm::Type::getInt8Ty(ctx_);
        case TypeKind::I32:
        case TypeKind::U32:
            return llvm::Type::getInt32Ty(ctx_);
        case TypeKind::I64:
        case TypeKind::U64:
            return llvm::Type::getInt64Ty(ctx_);
        case TypeKind::F32:
            return llvm::Type::getFloatTy(ctx_);
        case TypeKind::F64:
            return llvm::Type::getDoubleTy(ctx_);
        case TypeKind::StrZ:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::Handle:
        case TypeKind::Box:
        case TypeKind::Arc:
        case TypeKind::FnPtr:
            return llvm::PointerType::getUnqual(ctx_);
        case TypeKind::Own:
            if (!t.elem) {
                set_error("Own type missing inner elem in LLVM lowering");
                return nullptr;
            }
            return lower_mem_type(*t.elem, depth + 1);
        case TypeKind::Struct:
            return lower_struct_type(t.name, depth);
        case TypeKind::Enum:
            return lower_enum_type(t.name, depth);
        case TypeKind::Result:
            if (!t.elem || !t.err_type) {
                set_error("Result type missing ok/err type in LLVM lowering");
                return nullptr;
            }
            return lower_result_type(*t.elem, *t.err_type, depth);
        case TypeKind::Slice:
            if (!t.elem) {
                set_error("Slice type missing elem type in LLVM lowering");
                return nullptr;
            }
            return lower_slice_type(*t.elem);
        case TypeKind::MutSlice:
            if (!t.elem) {
                set_error("MutSlice type missing elem type in LLVM lowering");
                return nullptr;
            }
            return lower_mut_slice_type(*t.elem);
        case TypeKind::Buf:
            if (!t.elem) {
                set_error("Buf type missing elem type in LLVM lowering");
                return nullptr;
            }
            return lower_buf_type(*t.elem);
        case TypeKind::Vec:
            if (!t.elem) {
                set_error("Vec type missing elem type in LLVM lowering");
                return nullptr;
            }
            return lower_vec_type(*t.elem);
        case TypeKind::StackBuf: {
            if (!t.elem) {
                set_error("StackBuf type missing elem type in LLVM lowering");
                return nullptr;
            }
            if (t.array_len == 0) {
                set_error("StackBuf has zero length in LLVM lowering");
                return nullptr;
            }
            llvm::Type* elem_mem = lower_mem_type(*t.elem, depth + 1);
            if (elem_mem == nullptr) {
                return nullptr;
            }
            return llvm::ArrayType::get(elem_mem, t.array_len);
        }
        case TypeKind::Arena:
            return lower_arena_type();
        case TypeKind::Mutex:
            if (!t.elem) {
                set_error("Mutex type missing elem type in LLVM lowering");
                return nullptr;
            }
            return lower_mutex_type(*t.elem, depth);
        case TypeKind::CondVar:
            return lower_condvar_type();
        case TypeKind::RwLock:
            if (!t.elem) {
                set_error("RwLock type missing elem type in LLVM lowering");
                return nullptr;
            }
            return lower_rwlock_type(*t.elem, depth);
        case TypeKind::Atomic:
            if (!t.elem) {
                set_error("Atomic type missing elem type in LLVM lowering");
                return nullptr;
            }
            return lower_mem_type(*t.elem, depth + 1);
        case TypeKind::ThreadHandle:
            if (!t.elem) {
                set_error("ThreadHandle type missing return type in LLVM lowering");
                return nullptr;
            }
            return lower_thread_handle_type(*t.elem);
        case TypeKind::TypeParam:
        case TypeKind::TypeApp:
            set_error("Unspecialized generic type reached LLVM lowering: " + type_to_string(t));
            return nullptr;
    }
    set_error("Unsupported TelosType in LLVM lowering: " + type_to_string(t));
    return nullptr;
}

// SSA / scalar ABI value type: `bool` is `i1` (`zeroext` across scalar C ABI boundaries).
llvm::Type* ModuleLowerer::lower_ssa_type(const TelosType& t, uint32_t depth) {
    if (unwrap_own(t).kind == TypeKind::Bool) {
        return llvm::Type::getInt1Ty(ctx_);
    }
    return lower_mem_type(t, depth);
}

llvm::Value* ModuleLowerer::to_mem_value(llvm::Value* ssa_val, const TelosType& t) {
    if (unwrap_own(t).kind == TypeKind::Bool && ssa_val->getType()->isIntegerTy(1)) {
        return tag(builder_.CreateZExt(
            ssa_val, llvm::Type::getInt8Ty(ctx_), "bool.to_mem"));
    }
    return ssa_val;
}

llvm::Value* ModuleLowerer::from_mem_value(llvm::Value* mem_val, const TelosType& t) {
    if (unwrap_own(t).kind == TypeKind::Bool && mem_val->getType()->isIntegerTy(8)) {
        return tag(builder_.CreateICmpNE(
            mem_val,
            llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0),
            "bool.from_mem"));
    }
    return mem_val;
}

bool ModuleLowerer::lower_declared_types() {
    if (imports_ != nullptr) {
        std::vector<std::string> canon_struct_keys;
        canon_struct_keys.reserve(imports_->canonical_structs.size());
        for (const auto& [k, _] : imports_->canonical_structs) {
            canon_struct_keys.push_back(k);
        }
        std::sort(canon_struct_keys.begin(), canon_struct_keys.end());
        for (const auto& k : canon_struct_keys) {
            if (lower_struct_type(k) == nullptr) {
                return false;
            }
        }
        std::vector<std::string> canon_enum_keys;
        canon_enum_keys.reserve(imports_->canonical_enums.size());
        for (const auto& [k, _] : imports_->canonical_enums) {
            canon_enum_keys.push_back(k);
        }
        std::sort(canon_enum_keys.begin(), canon_enum_keys.end());
        for (const auto& k : canon_enum_keys) {
            if (lower_enum_type(k) == nullptr) {
                return false;
            }
        }
    }
    for (const auto& sd : mod_ir_.structs) {
        if (lower_struct_type(sd.name) == nullptr) {
            return false;
        }
    }
    for (const auto& ed : mod_ir_.enums) {
        if (lower_enum_type(ed.name) == nullptr) {
            return false;
        }
    }
    return true;
}

bool ModuleLowerer::classify_eightbytes(const TelosType& t,
                         uint64_t base_offset,
                         EightbyteInfo eb[2],
                         uint32_t depth) {
    if (depth > kMaxTypeDepth) {
        set_error("Aggregate classification nesting exceeds kMaxTypeDepth");
        return false;
    }
    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
    const TelosType& u = unwrap_own(t);
    switch (u.kind) {
        case TypeKind::Void:
            return true;
        case TypeKind::F64: {
            const uint64_t idx = base_offset / 8;
            if (idx >= 2) {
                set_error("F64 field offset exceeds 16-byte SysV aggregate classification");
                return false;
            }
            merge_eightbyte_class(eb[idx].cls, EightbyteClass::Sse);
            eb[idx].has_f64 = true;
            return true;
        }
        case TypeKind::F32: {
            const uint64_t idx = base_offset / 8;
            if (idx >= 2) {
                set_error("F32 field offset exceeds 16-byte SysV aggregate classification");
                return false;
            }
            merge_eightbyte_class(eb[idx].cls, EightbyteClass::Sse);
            if ((base_offset % 8) == 0) {
                eb[idx].has_f32_lo = true;
            } else {
                eb[idx].has_f32_hi = true;
            }
            return true;
        }
        case TypeKind::Bool:
        case TypeKind::U8:
        case TypeKind::I32:
        case TypeKind::U32:
        case TypeKind::I64:
        case TypeKind::U64:
        case TypeKind::StrZ:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::Handle:
        case TypeKind::Box:
        case TypeKind::Arc:
        case TypeKind::FnPtr: {
            const uint64_t idx = base_offset / 8;
            if (idx < 2) {
                merge_eightbyte_class(eb[idx].cls, EightbyteClass::Integer);
            }
            return true;
        }
        case TypeKind::Slice:
        case TypeKind::MutSlice:
        case TypeKind::Buf:
        case TypeKind::ThreadHandle: {
            const uint64_t idx0 = base_offset / 8;
            const uint64_t idx1 = (base_offset + 8) / 8;
            if (idx0 < 2) merge_eightbyte_class(eb[idx0].cls, EightbyteClass::Integer);
            if (idx1 < 2) merge_eightbyte_class(eb[idx1].cls, EightbyteClass::Integer);
            return true;
        }
        case TypeKind::Atomic: {
            const uint64_t idx = base_offset / 8;
            if (idx < 2) {
                merge_eightbyte_class(eb[idx].cls, EightbyteClass::Integer);
            }
            return true;
        }
        case TypeKind::Struct: {
            auto dit = struct_decls_.find(u.name);
            llvm::StructType* sty = lower_struct_type(u.name, depth);
            if (dit == struct_decls_.end() || sty == nullptr) {
                return false;
            }
            const StructDecl& sd = *dit->second;
            if (sd.fields.empty()) {
                const uint64_t idx = base_offset / 8;
                if (idx < 2) merge_eightbyte_class(eb[idx].cls, EightbyteClass::Integer);
                return true;
            }
            const llvm::StructLayout* sl = dl.getStructLayout(sty);
            for (size_t i = 0; i < sd.fields.size(); ++i) {
                const unsigned llvm_idx = struct_field_llvm_index(u.name, i);
                if (!classify_eightbytes(
                        sd.fields[i].type,
                        base_offset + sl->getElementOffset(llvm_idx),
                        eb,
                        depth + 1)) {
                    return false;
                }
            }
            return true;
        }
        case TypeKind::StackBuf: {
            if (!u.elem) {
                return false;
            }
            llvm::Type* elem_ty = lower_mem_type(*u.elem, depth + 1);
            if (elem_ty == nullptr) {
                return false;
            }
            const uint64_t elem_sz = dl.getTypeAllocSize(elem_ty);
            for (uint64_t i = 0; i < u.array_len; ++i) {
                if (!classify_eightbytes(*u.elem, base_offset + i * elem_sz, eb, depth + 1)) {
                    return false;
                }
            }
            return true;
        }
        case TypeKind::Enum: {
            auto dit = enum_decls_.find(u.name);
            llvm::StructType* ety = lower_enum_type(u.name, depth);
            if (dit == enum_decls_.end() || ety == nullptr) {
                return false;
            }
            const uint64_t tag_idx = base_offset / 8;
            if (tag_idx < 2) merge_eightbyte_class(eb[tag_idx].cls, EightbyteClass::Integer);
            if (ety->getNumElements() > 1) {
                const uint64_t payload_off =
                    base_offset + dl.getStructLayout(ety)->getElementOffset(1);
                for (const auto& v : dit->second->variants) {
                    if (v.payload.has_value()) {
                        if (!classify_eightbytes(*v.payload, payload_off, eb, depth + 1)) {
                            return false;
                        }
                    }
                }
            }
            return true;
        }
        case TypeKind::Result: {
            if (!u.elem || !u.err_type) {
                return false;
            }
            llvm::StructType* rty = lower_result_type(*u.elem, *u.err_type, depth);
            if (rty == nullptr) {
                return false;
            }
            const uint64_t tag_idx = base_offset / 8;
            if (tag_idx < 2) merge_eightbyte_class(eb[tag_idx].cls, EightbyteClass::Integer);
            if (rty->getNumElements() > 1) {
                const uint64_t payload_off =
                    base_offset + dl.getStructLayout(rty)->getElementOffset(1);
                if (u.elem->kind != TypeKind::Void) {
                    if (!classify_eightbytes(*u.elem, payload_off, eb, depth + 1)) {
                        return false;
                    }
                }
                if (u.err_type->kind != TypeKind::Void) {
                    if (!classify_eightbytes(*u.err_type, payload_off, eb, depth + 1)) {
                        return false;
                    }
                }
            }
            return true;
        }
        case TypeKind::Own:
        case TypeKind::Arena:
        case TypeKind::Vec:
        case TypeKind::Mutex:
        case TypeKind::CondVar:
        case TypeKind::RwLock:
        case TypeKind::TypeParam:
        case TypeKind::TypeApp:
            set_error("Unsupported type in SysV aggregate classification: " + type_to_string(u));
            return false;
    }
    return false;
}

llvm::Type* ModuleLowerer::eightbyte_to_llvm_type(const EightbyteInfo& eb, uint64_t eb_bytes) {
    if (eb.cls == EightbyteClass::Sse) {
        if (eb.has_f64) {
            return llvm::Type::getDoubleTy(ctx_);
        }
        if (eb.has_f32_lo && eb.has_f32_hi) {
            return llvm::FixedVectorType::get(llvm::Type::getFloatTy(ctx_), 2);
        }
        if (eb.has_f32_lo && !eb.has_f32_hi) {
            return llvm::Type::getFloatTy(ctx_);
        }
        set_error("Unsupported mixed SSE eightbyte layout in x86-64 System V ABI");
        return nullptr;
    }
    return llvm::IntegerType::get(ctx_, static_cast<unsigned>(eb_bytes * 8));
}

std::optional<ModuleLowerer::FnAbi> ModuleLowerer::compute_fn_abi(const std::vector<ParamDecl>& params,
                                    const TelosType& ret_type,
                                    bool is_c_abi_boundary,
                                    std::string_view fn_name) {
    FnAbi abi;
    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();

    // Fail closed on C ABI boundaries passing/returning Mutex<T> or Atomic<T> by value
    // (Ref<Mutex<T>> / Ref<Atomic<T>> and internal functions remain allowed).
    if (is_c_abi_boundary) {
        auto is_non_c_abi_by_value = [](const TelosType& ty) noexcept -> bool {
            const TypeKind k = unwrap_own(ty).kind;
            return k == TypeKind::Mutex || k == TypeKind::Atomic || k == TypeKind::StackBuf ||
                   k == TypeKind::CondVar || k == TypeKind::RwLock;
        };
        if (is_non_c_abi_by_value(ret_type)) {
            set_error("C ABI boundary function '" + std::string(fn_name) +
                      "' cannot return '" + type_to_string(ret_type) + "' by value");
            return std::nullopt;
        }
        for (const auto& p : params) {
            if (is_non_c_abi_by_value(p.type)) {
                set_error("C ABI boundary function '" + std::string(fn_name) +
                          "' cannot accept '" + type_to_string(p.type) + "' by value");
                return std::nullopt;
            }
        }
    }

    // Fail closed on non-x86-64-SysV C ABI boundaries that pass/return aggregates by value
    // rather than emitting target-mismatched raw LLVM aggregate signatures.
    if (!is_x86_64_sysv_ && is_c_abi_boundary) {
        bool has_agg = is_aggregate_telos_type(ret_type);
        for (const auto& p : params) {
            if (is_aggregate_telos_type(p.type)) {
                has_agg = true;
                break;
            }
        }
        if (has_agg) {
            set_error("By-value aggregate C ABI lowering for '" + std::string(fn_name) +
                      "' is only supported on x86-64 System V targets (requested target: '" +
                      target_triple_ + "')");
            return std::nullopt;
        }
    }

    // 1. Return ABI
    llvm::Type* ret_mem_ty = lower_mem_type(ret_type);
    llvm::Type* ret_ssa_ty = lower_ssa_type(ret_type);
    if (ret_mem_ty == nullptr || ret_ssa_ty == nullptr) {
        return std::nullopt;
    }
    abi.ret.telos_type = ret_type;
    abi.ret.mem_ty = ret_mem_ty;
    abi.ret.abi_ty = ret_ssa_ty;

    unsigned remaining_gprs = 6;
    unsigned remaining_sses = 8;
    if (is_x86_64_sysv_ && is_aggregate_telos_type(ret_type)) {
        const uint64_t sz = dl.getTypeAllocSize(ret_mem_ty);
        const llvm::Align al(effective_type_align(ret_type));
        abi.ret.size = sz;
        abi.ret.align = al;
        const TypeKind unwrapped_k = unwrap_own(ret_type).kind;
        if (sz > 16) {
            abi.ret.kind = AbiKind::SRet;
            abi.ret.abi_ty = llvm::Type::getVoidTy(ctx_);
            if (remaining_gprs > 0) --remaining_gprs;  // hidden sret ptr takes %rdi
        } else if (sz > 8) {
            if (unwrapped_k == TypeKind::Slice || unwrapped_k == TypeKind::MutSlice ||
                unwrapped_k == TypeKind::Buf) {
                abi.ret.kind = AbiKind::DirectSlice;
                abi.ret.abi_ty = ret_mem_ty;  // { ptr, i64 } -> %rax, %rdx
            } else {
                EightbyteInfo eb[2];
                if (!classify_eightbytes(ret_type, 0, eb)) {
                    return std::nullopt;
                }
                llvm::Type* lo_ty = eightbyte_to_llvm_type(eb[0], 8);
                llvm::Type* hi_ty = eightbyte_to_llvm_type(eb[1], sz - 8);
                if (lo_ty == nullptr || hi_ty == nullptr) {
                    return std::nullopt;
                }
                abi.ret.kind = AbiKind::CoercePair;
                abi.ret.lo_ty = lo_ty;
                abi.ret.hi_ty = hi_ty;
                abi.ret.abi_ty = llvm::StructType::get(ctx_, {lo_ty, hi_ty});
            }
        } else if (sz >= 1) {
            EightbyteInfo eb[2];
            if (!classify_eightbytes(ret_type, 0, eb)) {
                return std::nullopt;
            }
            llvm::Type* single_ty = eightbyte_to_llvm_type(eb[0], sz);
            if (single_ty == nullptr) {
                return std::nullopt;
            }
            abi.ret.kind = AbiKind::CoerceInt;
            abi.ret.lo_ty = single_ty;
            abi.ret.abi_ty = single_ty;
        }
    }

    // 2. Parameter ABIs
    abi.params.reserve(params.size());
    for (const auto& p : params) {
        llvm::Type* p_mem_ty = lower_mem_type(p.type);
        llvm::Type* p_ssa_ty = lower_ssa_type(p.type);
        if (p_mem_ty == nullptr || p_ssa_ty == nullptr) {
            return std::nullopt;
        }
        ArgOrRetAbi pabi;
        pabi.telos_type = p.type;
        pabi.mem_ty = p_mem_ty;
        pabi.abi_ty = p_ssa_ty;

        if (is_x86_64_sysv_ && is_aggregate_telos_type(p.type)) {
            const uint64_t sz = dl.getTypeAllocSize(p_mem_ty);
            const llvm::Align al(effective_type_align(p.type));
            pabi.size = sz;
            pabi.align = al;
            const TypeKind unwrapped_k = unwrap_own(p.type).kind;
            if (sz > 16) {
                pabi.kind = AbiKind::ByVal;
                pabi.abi_ty = llvm::PointerType::getUnqual(ctx_);
            } else if (sz > 8) {
                if (unwrapped_k == TypeKind::Slice || unwrapped_k == TypeKind::MutSlice ||
                    unwrapped_k == TypeKind::Buf) {
                    if (remaining_gprs >= 2) {
                        remaining_gprs -= 2;
                        pabi.kind = AbiKind::DirectSlice;
                        pabi.abi_ty = p_mem_ty;  // { ptr, i64 } -> 2 GPRs
                    } else {
                        pabi.kind = AbiKind::ByVal;
                        pabi.abi_ty = llvm::PointerType::getUnqual(ctx_);
                    }
                } else {
                    EightbyteInfo eb[2];
                    if (!classify_eightbytes(p.type, 0, eb)) {
                        return std::nullopt;
                    }
                    const unsigned need_gpr =
                        (eb[0].cls != EightbyteClass::Sse ? 1u : 0u) +
                        (eb[1].cls != EightbyteClass::Sse ? 1u : 0u);
                    const unsigned need_sse =
                        (eb[0].cls == EightbyteClass::Sse ? 1u : 0u) +
                        (eb[1].cls == EightbyteClass::Sse ? 1u : 0u);
                    if (remaining_gprs >= need_gpr && remaining_sses >= need_sse) {
                        remaining_gprs -= need_gpr;
                        remaining_sses -= need_sse;
                        llvm::Type* lo_ty = eightbyte_to_llvm_type(eb[0], 8);
                        llvm::Type* hi_ty = eightbyte_to_llvm_type(eb[1], sz - 8);
                        if (lo_ty == nullptr || hi_ty == nullptr) {
                            return std::nullopt;
                        }
                        pabi.kind = AbiKind::CoercePair;
                        pabi.lo_ty = lo_ty;
                        pabi.hi_ty = hi_ty;
                        pabi.abi_ty = llvm::StructType::get(ctx_, {lo_ty, hi_ty});
                    } else {
                        // System V ABI: cannot split 16-byte struct across registers and stack
                        pabi.kind = AbiKind::ByVal;
                        pabi.abi_ty = llvm::PointerType::getUnqual(ctx_);
                    }
                }
            } else if (sz >= 1) {
                EightbyteInfo eb[2];
                if (!classify_eightbytes(p.type, 0, eb)) {
                    return std::nullopt;
                }
                llvm::Type* single_ty = eightbyte_to_llvm_type(eb[0], sz);
                if (single_ty == nullptr) {
                    return std::nullopt;
                }
                pabi.kind = AbiKind::CoerceInt;
                pabi.lo_ty = single_ty;
                pabi.abi_ty = single_ty;
                if (eb[0].cls == EightbyteClass::Sse) {
                    if (remaining_sses > 0) --remaining_sses;
                } else {
                    if (remaining_gprs > 0) --remaining_gprs;
                }
            }
        } else {
            const TypeKind pk = unwrap_own(p.type).kind;
            if (is_float_kind(pk)) {
                if (remaining_sses > 0) --remaining_sses;
            } else {
                if (remaining_gprs > 0) --remaining_gprs;
            }
        }

        abi.params.push_back(std::move(pabi));
    }

    return abi;
}

llvm::FunctionType* ModuleLowerer::make_llvm_fn_type(const FnAbi& abi) {
    std::vector<llvm::Type*> llvm_params;
    llvm_params.reserve(abi.params.size() + (abi.ret.kind == AbiKind::SRet ? 1 : 0));
    if (abi.ret.kind == AbiKind::SRet) {
        llvm_params.push_back(llvm::PointerType::getUnqual(ctx_));
    }
    for (const auto& p : abi.params) {
        llvm_params.push_back(p.abi_ty);
    }
    return llvm::FunctionType::get(abi.ret.abi_ty, llvm_params, /*isVarArg=*/false);
}

void ModuleLowerer::attach_abi_param_ret_attrs(llvm::Function* fn,
                                const FnAbi& abi,
                                bool is_extern) {
    unsigned llvm_arg_idx = 0;
    if (abi.ret.kind == AbiKind::SRet) {
        fn->addParamAttr(0, llvm::Attribute::getWithStructRetType(ctx_, abi.ret.mem_ty));
        fn->addParamAttr(0, llvm::Attribute::NoAlias);
        fn->addParamAttr(0, llvm::Attribute::getWithAlignment(ctx_, abi.ret.align));
        llvm_arg_idx = 1;
    } else if (abi.ret.kind == AbiKind::Direct && needs_zext_abi(unwrap_own(abi.ret.telos_type).kind)) {
        fn->addRetAttr(llvm::Attribute::ZExt);
    }

    for (size_t i = 0; i < abi.params.size(); ++i, ++llvm_arg_idx) {
        const auto& p = abi.params[i];
        const TypeKind pk = p.telos_type.kind;
        if (p.kind == AbiKind::ByVal) {
            fn->addParamAttr(llvm_arg_idx, llvm::Attribute::getWithByValType(ctx_, p.mem_ty));
            fn->addParamAttr(llvm_arg_idx, llvm::Attribute::getWithAlignment(ctx_, p.align));
        } else if (p.kind == AbiKind::Direct) {
            if (needs_zext_abi(unwrap_own(p.telos_type).kind)) {
                fn->addParamAttr(llvm_arg_idx, llvm::Attribute::ZExt);
            }
            if (pk == TypeKind::MutRef) {
                fn->addParamAttr(llvm_arg_idx, llvm::Attribute::NoAlias);
                fn->addParamAttr(llvm_arg_idx, llvm::Attribute::NonNull);
            } else if (pk == TypeKind::Ref) {
                if (!type_contains_interior_mutability(
                        p.telos_type, struct_decls_, enum_decls_)) {
                    fn->addParamAttr(llvm_arg_idx, llvm::Attribute::ReadOnly);
                }
                fn->addParamAttr(llvm_arg_idx, llvm::Attribute::NonNull);
            } else if (is_extern && pk == TypeKind::StrZ) {
                fn->addParamAttr(llvm_arg_idx, llvm::Attribute::ReadOnly);
                fn->addParamAttr(llvm_arg_idx, llvm::Attribute::NoUndef);
            }
        }
    }
}

llvm::Constant* ModuleLowerer::const_to_mem(llvm::Constant* c, const TelosType& t) {
    if (c == nullptr) {
        return nullptr;
    }
    if (unwrap_own(t).kind == TypeKind::Bool && c->getType()->isIntegerTy(1)) {
        if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(c)) {
            return llvm::ConstantInt::get(
                llvm::Type::getInt8Ty(ctx_), ci->isZero() ? 0u : 1u);
        }
    }
    return c;
}

bool ModuleLowerer::serialize_const_bytes(llvm::Constant* c,
                           std::vector<uint8_t>& buf,
                           uint64_t offset) {
    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
    if (c == nullptr || llvm::isa<llvm::ConstantAggregateZero>(c) ||
        llvm::isa<llvm::ConstantPointerNull>(c)) {
        return true;
    }
    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(c)) {
        const uint64_t sz = dl.getTypeStoreSize(ci->getType());
        if (offset + sz > buf.size()) {
            return false;
        }
        const uint64_t raw = ci->getZExtValue();
        for (uint64_t b = 0; b < sz; ++b) {
            buf[offset + b] = static_cast<uint8_t>((raw >> (b * 8)) & 0xFFu);
        }
        return true;
    }
    if (auto* cf = llvm::dyn_cast<llvm::ConstantFP>(c)) {
        const llvm::APInt bits = cf->getValueAPF().bitcastToAPInt();
        const uint64_t sz = dl.getTypeStoreSize(cf->getType());
        if (offset + sz > buf.size()) {
            return false;
        }
        const uint64_t raw = bits.getZExtValue();
        for (uint64_t b = 0; b < sz; ++b) {
            buf[offset + b] = static_cast<uint8_t>((raw >> (b * 8)) & 0xFFu);
        }
        return true;
    }
    if (auto* cs = llvm::dyn_cast<llvm::ConstantStruct>(c)) {
        const llvm::StructLayout* sl = dl.getStructLayout(cs->getType());
        for (unsigned i = 0; i < cs->getNumOperands(); ++i) {
            if (!serialize_const_bytes(
                    cs->getOperand(i), buf, offset + sl->getElementOffset(i))) {
                return false;
            }
        }
        return true;
    }
    if (auto* ca = llvm::dyn_cast<llvm::ConstantArray>(c)) {
        const uint64_t elem_sz = dl.getTypeAllocSize(ca->getType()->getElementType());
        for (unsigned i = 0; i < ca->getNumOperands(); ++i) {
            if (!serialize_const_bytes(ca->getOperand(i), buf, offset + i * elem_sz)) {
                return false;
            }
        }
        return true;
    }
    if (auto* cds = llvm::dyn_cast<llvm::ConstantDataSequential>(c)) {
        const uint64_t elem_sz = dl.getTypeAllocSize(cds->getElementType());
        for (unsigned i = 0; i < cds->getNumElements(); ++i) {
            if (!serialize_const_bytes(
                    cds->getElementAsConstant(i), buf, offset + i * elem_sz)) {
                return false;
            }
        }
        return true;
    }
    return false;
}

llvm::Constant* ModuleLowerer::pack_const_tagged_union(llvm::StructType* union_ty,
                                        int32_t tag_idx,
                                        llvm::Constant* payload_mem) {
    llvm::Constant* tag_c =
        llvm::ConstantInt::getSigned(llvm::Type::getInt32Ty(ctx_), tag_idx);
    if (union_ty->getNumElements() == 1) {
        return llvm::ConstantStruct::get(union_ty, {tag_c});
    }
    auto* arr_ty = llvm::cast<llvm::ArrayType>(union_ty->getElementType(1));
    if (payload_mem == nullptr) {
        return llvm::ConstantStruct::get(
            union_ty, {tag_c, llvm::ConstantAggregateZero::get(arr_ty)});
    }
    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
    const uint64_t arr_bytes = dl.getTypeAllocSize(arr_ty);
    std::vector<uint8_t> bytes(arr_bytes, 0u);
    if (!serialize_const_bytes(payload_mem, bytes, 0)) {
        if (auto* gv = llvm::dyn_cast<llvm::GlobalValue>(payload_mem)) {
            llvm::Type* elem_ty = arr_ty->getElementType();
            if (elem_ty->isIntegerTy(64) && arr_ty->getNumElements() >= 1) {
                std::vector<llvm::Constant*> elems(
                    arr_ty->getNumElements(), llvm::ConstantInt::get(elem_ty, 0));
                elems[0] = llvm::ConstantExpr::getPtrToInt(gv, elem_ty);
                return llvm::ConstantStruct::get(
                    union_ty, {tag_c, llvm::ConstantArray::get(arr_ty, elems)});
            }
        }
        set_error("Unsupported relocatable constant payload in global union initializer");
        return nullptr;
    }
    llvm::Type* elem_ty = arr_ty->getElementType();
    const uint64_t elem_sz = dl.getTypeAllocSize(elem_ty);
    std::vector<llvm::Constant*> elems;
    elems.reserve(arr_ty->getNumElements());
    for (uint64_t i = 0; i < arr_ty->getNumElements(); ++i) {
        uint64_t word = 0;
        for (uint64_t b = 0; b < elem_sz; ++b) {
            word |= static_cast<uint64_t>(bytes[i * elem_sz + b]) << (b * 8);
        }
        elems.push_back(llvm::ConstantInt::get(elem_ty, word));
    }
    return llvm::ConstantStruct::get(
        union_ty, {tag_c, llvm::ConstantArray::get(arr_ty, elems)});
}

ModuleLowerer::ConstTypedVal ModuleLowerer::lower_const_init_ssa(const Expr& expr, uint32_t depth) {
    if (depth > kMaxIrDepth) {
        set_error("Constant global initializer nesting depth exceeds kMaxIrDepth");
        return {};
    }
    return std::visit(
        [&](const auto& node) -> ConstTypedVal {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                return {llvm::ConstantInt::getBool(ctx_, node.value),
                        TelosType{TypeKind::Bool}};
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                return {llvm::ConstantInt::getSigned(llvm::Type::getInt32Ty(ctx_), node.value),
                        TelosType{TypeKind::I32}};
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                return {llvm::ConstantInt::getSigned(llvm::Type::getInt64Ty(ctx_), node.value),
                        TelosType{TypeKind::I64}};
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                return {llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_),
                                               static_cast<uint64_t>(node.value),
                                               /*isSigned=*/false),
                        TelosType{TypeKind::U32}};
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                return {llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_),
                                               node.value,
                                               /*isSigned=*/false),
                        TelosType{TypeKind::U64}};
            } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                return {llvm::ConstantFP::get(ctx_, llvm::APFloat(node.value)),
                        TelosType{TypeKind::F32}};
            } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                return {llvm::ConstantFP::get(ctx_, llvm::APFloat(node.value)),
                        TelosType{TypeKind::F64}};
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                return {intern_string_literal(node.value), TelosType{TypeKind::StrZ}};
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (!node.operand) {
                    set_error("Null unary operand in global constant initializer");
                    return {};
                }
                ConstTypedVal op = lower_const_init_ssa(*node.operand, depth + 1);
                if (op.val == nullptr) {
                    return {};
                }
                const TypeKind k = unwrap_own(op.type).kind;
                if (node.op == UnaryOp::Neg) {
                    if (auto* cf = llvm::dyn_cast<llvm::ConstantFP>(op.val)) {
                        llvm::APFloat v = cf->getValueAPF();
                        v.changeSign();
                        return {llvm::ConstantFP::get(ctx_, v), op.type};
                    }
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(op.val)) {
                        if (is_signed_int_kind(k) && ci->getValue().isMinSignedValue()) {
                            set_error("Signed integer negation overflow in global constant initializer");
                            return {};
                        }
                        return {llvm::ConstantInt::get(ctx_, -ci->getValue()), op.type};
                    }
                } else if (node.op == UnaryOp::Not && k == TypeKind::Bool) {
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(op.val)) {
                        return {llvm::ConstantInt::getBool(ctx_, ci->isZero()),
                                TelosType{TypeKind::Bool}};
                    }
                } else if (node.op == UnaryOp::BitNot) {
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(op.val)) {
                        return {llvm::ConstantInt::get(ctx_, ~ci->getValue()), op.type};
                    }
                } else if (node.op == UnaryOp::BitCtz) {
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(op.val)) {
                        return {llvm::ConstantInt::get(
                                    op.val->getType(), ci->getValue().countTrailingZeros()),
                                op.type};
                    }
                } else if (node.op == UnaryOp::BitClz) {
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(op.val)) {
                        return {llvm::ConstantInt::get(
                                    op.val->getType(), ci->getValue().countLeadingZeros()),
                                op.type};
                    }
                } else if (node.op == UnaryOp::BitPopcnt) {
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(op.val)) {
                        return {llvm::ConstantInt::get(
                                    op.val->getType(), ci->getValue().popcount()),
                                op.type};
                    }
                } else if (node.op == UnaryOp::BitBswap) {
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(op.val)) {
                        return {llvm::ConstantInt::get(ctx_, ci->getValue().byteSwap()), op.type};
                    }
                }
                set_error("Unsupported unary operation in global constant initializer");
                return {};
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (!node.lhs || !node.rhs) {
                    set_error("Null binary operand in global constant initializer");
                    return {};
                }
                if (node.op == BinaryOp::And || node.op == BinaryOp::Or) {
                    ConstTypedVal lv = lower_const_init_ssa(*node.lhs, depth + 1);
                    if (lv.val == nullptr) {
                        return {};
                    }
                    auto* li = llvm::dyn_cast<llvm::ConstantInt>(lv.val);
                    if (li == nullptr || unwrap_own(lv.type).kind != TypeKind::Bool) {
                        set_error("Non-constant bool LHS in logical global initializer");
                        return {};
                    }
                    if (node.op == BinaryOp::And && li->isZero()) {
                        return {llvm::ConstantInt::getBool(ctx_, false),
                                TelosType{TypeKind::Bool}};
                    }
                    if (node.op == BinaryOp::Or && !li->isZero()) {
                        return {llvm::ConstantInt::getBool(ctx_, true),
                                TelosType{TypeKind::Bool}};
                    }
                    ConstTypedVal rv = lower_const_init_ssa(*node.rhs, depth + 1);
                    if (rv.val == nullptr) {
                        return {};
                    }
                    auto* ri = llvm::dyn_cast<llvm::ConstantInt>(rv.val);
                    if (ri == nullptr || unwrap_own(rv.type).kind != TypeKind::Bool) {
                        set_error("Non-constant bool RHS in logical global initializer");
                        return {};
                    }
                    return {llvm::ConstantInt::getBool(ctx_, !ri->isZero()),
                            TelosType{TypeKind::Bool}};
                }
                ConstTypedVal lv = lower_const_init_ssa(*node.lhs, depth + 1);
                if (lv.val == nullptr) {
                    return {};
                }
                ConstTypedVal rv = lower_const_init_ssa(*node.rhs, depth + 1);
                if (rv.val == nullptr) {
                    return {};
                }
                const TypeKind lk = unwrap_own(lv.type).kind;
                if (is_float_kind(lk)) {
                    auto* lf = llvm::dyn_cast<llvm::ConstantFP>(lv.val);
                    auto* rf = llvm::dyn_cast<llvm::ConstantFP>(rv.val);
                    if (lf == nullptr || rf == nullptr) {
                        set_error("Non-constant float operand in global initializer");
                        return {};
                    }
                    llvm::APFloat a = lf->getValueAPF();
                    const llvm::APFloat& b = rf->getValueAPF();
                    const auto rm = llvm::APFloat::rmNearestTiesToEven;
                    switch (node.op) {
                        case BinaryOp::Add:
                            a.add(b, rm);
                            return {llvm::ConstantFP::get(ctx_, a), lv.type};
                        case BinaryOp::Sub:
                            a.subtract(b, rm);
                            return {llvm::ConstantFP::get(ctx_, a), lv.type};
                        case BinaryOp::Mul:
                            a.multiply(b, rm);
                            return {llvm::ConstantFP::get(ctx_, a), lv.type};
                        case BinaryOp::Div:
                            a.divide(b, rm);
                            return {llvm::ConstantFP::get(ctx_, a), lv.type};
                        case BinaryOp::Eq:
                            return {llvm::ConstantInt::getBool(
                                        ctx_, a.compare(b) == llvm::APFloat::cmpEqual),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Neq:
                            return {llvm::ConstantInt::getBool(
                                        ctx_, a.compare(b) != llvm::APFloat::cmpEqual),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Lt:
                            return {llvm::ConstantInt::getBool(
                                        ctx_, a.compare(b) == llvm::APFloat::cmpLessThan),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Lte: {
                            auto cmp = a.compare(b);
                            return {llvm::ConstantInt::getBool(
                                        ctx_, cmp == llvm::APFloat::cmpLessThan ||
                                                  cmp == llvm::APFloat::cmpEqual),
                                    TelosType{TypeKind::Bool}};
                        }
                        case BinaryOp::Gt:
                            return {llvm::ConstantInt::getBool(
                                        ctx_, a.compare(b) == llvm::APFloat::cmpGreaterThan),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Gte: {
                            auto cmp = a.compare(b);
                            return {llvm::ConstantInt::getBool(
                                        ctx_, cmp == llvm::APFloat::cmpGreaterThan ||
                                                  cmp == llvm::APFloat::cmpEqual),
                                    TelosType{TypeKind::Bool}};
                        }
                        default:
                            set_error("Unsupported float binary op in global initializer");
                            return {};
                    }
                }
                auto* li = llvm::dyn_cast<llvm::ConstantInt>(lv.val);
                auto* ri = llvm::dyn_cast<llvm::ConstantInt>(rv.val);
                if (li == nullptr || ri == nullptr) {
                    set_error("Non-constant integer operand in global initializer");
                    return {};
                }
                const llvm::APInt& a = li->getValue();
                const llvm::APInt& b = ri->getValue();
                const bool is_u = is_unsigned_int_kind(lk);
                switch (node.op) {
                    case BinaryOp::Add:
                        if (is_signed_int_kind(lk)) {
                            bool ov = false;
                            llvm::APInt res = a.sadd_ov(b, ov);
                            if (ov) {
                                set_error("Signed addition overflow in global constant initializer");
                                return {};
                            }
                            return {llvm::ConstantInt::get(ctx_, res), lv.type};
                        }
                        return {llvm::ConstantInt::get(ctx_, a + b), lv.type};
                    case BinaryOp::Sub:
                        if (is_signed_int_kind(lk)) {
                            bool ov = false;
                            llvm::APInt res = a.ssub_ov(b, ov);
                            if (ov) {
                                set_error("Signed subtraction overflow in global constant initializer");
                                return {};
                            }
                            return {llvm::ConstantInt::get(ctx_, res), lv.type};
                        }
                        return {llvm::ConstantInt::get(ctx_, a - b), lv.type};
                    case BinaryOp::Mul:
                        if (is_signed_int_kind(lk)) {
                            bool ov = false;
                            llvm::APInt res = a.smul_ov(b, ov);
                            if (ov) {
                                set_error("Signed multiplication overflow in global constant initializer");
                                return {};
                            }
                            return {llvm::ConstantInt::get(ctx_, res), lv.type};
                        }
                        return {llvm::ConstantInt::get(ctx_, a * b), lv.type};
                    case BinaryOp::Div:
                        if (b.isZero()) {
                            set_error("Division by zero in global constant initializer");
                            return {};
                        }
                        if (!is_u && a.isMinSignedValue() && b.isAllOnes()) {
                            set_error("Signed division overflow (INT_MIN / -1) in global constant initializer");
                            return {};
                        }
                        return {llvm::ConstantInt::get(ctx_, is_u ? a.udiv(b) : a.sdiv(b)),
                                lv.type};
                    case BinaryOp::Rem:
                        if (b.isZero()) {
                            set_error("Remainder by zero in global constant initializer");
                            return {};
                        }
                        if (!is_u && a.isMinSignedValue() && b.isAllOnes()) {
                            set_error("Signed remainder overflow (INT_MIN % -1) in global constant initializer");
                            return {};
                        }
                        return {llvm::ConstantInt::get(ctx_, is_u ? a.urem(b) : a.srem(b)),
                                lv.type};
                    case BinaryOp::BitAnd:
                        return {llvm::ConstantInt::get(ctx_, a & b), lv.type};
                    case BinaryOp::BitOr:
                        return {llvm::ConstantInt::get(ctx_, a | b), lv.type};
                    case BinaryOp::BitXor:
                        return {llvm::ConstantInt::get(ctx_, a ^ b), lv.type};
                    case BinaryOp::Shl:
                        if (b.uge(a.getBitWidth())) {
                            set_error("Shift count out of range in global constant initializer");
                            return {};
                        }
                        return {llvm::ConstantInt::get(ctx_, a.shl(b)), lv.type};
                    case BinaryOp::Shr:
                        if (b.uge(a.getBitWidth())) {
                            set_error("Shift count out of range in global constant initializer");
                            return {};
                        }
                        return {llvm::ConstantInt::get(ctx_, is_u ? a.lshr(b) : a.ashr(b)),
                                lv.type};
                    case BinaryOp::Eq:
                        return {llvm::ConstantInt::getBool(ctx_, a == b),
                                TelosType{TypeKind::Bool}};
                    case BinaryOp::Neq:
                        return {llvm::ConstantInt::getBool(ctx_, a != b),
                                TelosType{TypeKind::Bool}};
                    case BinaryOp::Lt:
                        return {llvm::ConstantInt::getBool(ctx_, is_u ? a.ult(b) : a.slt(b)),
                                TelosType{TypeKind::Bool}};
                    case BinaryOp::Lte:
                        return {llvm::ConstantInt::getBool(ctx_, is_u ? a.ule(b) : a.sle(b)),
                                TelosType{TypeKind::Bool}};
                    case BinaryOp::Gt:
                        return {llvm::ConstantInt::getBool(ctx_, is_u ? a.ugt(b) : a.sgt(b)),
                                TelosType{TypeKind::Bool}};
                    case BinaryOp::Gte:
                        return {llvm::ConstantInt::getBool(ctx_, is_u ? a.uge(b) : a.sge(b)),
                                TelosType{TypeKind::Bool}};
                    case BinaryOp::And:
                    case BinaryOp::Or:
                        break;
                }
                set_error("Unsupported binary op in global constant initializer");
                return {};
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                if (!node.operand) {
                    set_error("Null operand in constant Cast");
                    return {};
                }
                ConstTypedVal ov = lower_const_init_ssa(*node.operand, depth + 1);
                if (ov.val == nullptr) {
                    return {};
                }
                const TypeKind src_k = unwrap_own(ov.type).kind;
                const TypeKind dst_k = unwrap_own(node.target_type).kind;
                if (src_k == dst_k) {
                    return {ov.val, node.target_type};
                }
                llvm::Type* dst_ty = lower_ssa_type(node.target_type);
                if (dst_ty == nullptr) {
                    return {};
                }
                if (dst_k == TypeKind::Bool) {
                    if (auto* cf = llvm::dyn_cast<llvm::ConstantFP>(ov.val)) {
                        return {llvm::ConstantInt::getBool(ctx_, !cf->isZero()),
                                TelosType{TypeKind::Bool}};
                    }
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(ov.val)) {
                        return {llvm::ConstantInt::getBool(ctx_, !ci->isZero()),
                                TelosType{TypeKind::Bool}};
                    }
                } else if (is_float_kind(dst_k)) {
                    const auto& sem = (dst_k == TypeKind::F32)
                                          ? llvm::APFloat::IEEEsingle()
                                          : llvm::APFloat::IEEEdouble();
                    if (auto* cf = llvm::dyn_cast<llvm::ConstantFP>(ov.val)) {
                        llvm::APFloat res = cf->getValueAPF();
                        bool loses_info = false;
                        res.convert(sem, llvm::APFloat::rmNearestTiesToEven, &loses_info);
                        return {llvm::ConstantFP::get(ctx_, res), node.target_type};
                    }
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(ov.val)) {
                        llvm::APFloat res(sem);
                        res.convertFromAPInt(
                            ci->getValue(),
                            is_signed_int_kind(src_k),
                            llvm::APFloat::rmNearestTiesToEven);
                        return {llvm::ConstantFP::get(ctx_, res), node.target_type};
                    }
                } else {
                    const unsigned dst_bits = dst_ty->getIntegerBitWidth();
                    if (auto* cf = llvm::dyn_cast<llvm::ConstantFP>(ov.val)) {
                        llvm::APSInt out(dst_bits, !is_signed_int_kind(dst_k));
                        bool is_exact = false;
                        const auto status = cf->getValueAPF().convertToInteger(
                            out, llvm::APFloat::rmTowardZero, &is_exact);
                        if ((status & llvm::APFloat::opInvalidOp) != 0) {
                            set_error("Float-to-integer cast out of range or NaN in global constant initializer");
                            return {};
                        }
                        return {llvm::ConstantInt::get(ctx_, out), node.target_type};
                    }
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(ov.val)) {
                        const llvm::APInt& v = ci->getValue();
                        llvm::APInt res = v;
                        if (dst_bits < v.getBitWidth()) {
                            res = v.trunc(dst_bits);
                        } else if (dst_bits > v.getBitWidth()) {
                            res = is_signed_int_kind(src_k) ? v.sext(dst_bits)
                                                            : v.zext(dst_bits);
                        }
                        return {llvm::ConstantInt::get(ctx_, res), node.target_type};
                    }
                }
                set_error("Unsupported Cast in global constant initializer");
                return {};
            } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                if (!node.operand) {
                    set_error("Null operand in constant BitCast");
                    return {};
                }
                ConstTypedVal ov = lower_const_init_ssa(*node.operand, depth + 1);
                if (ov.val == nullptr) {
                    return {};
                }
                const TypeKind src_k = unwrap_own(ov.type).kind;
                const TypeKind dst_k = unwrap_own(node.target_type).kind;
                if (src_k == TypeKind::F64 && dst_k == TypeKind::U64) {
                    if (auto* cf = llvm::dyn_cast<llvm::ConstantFP>(ov.val)) {
                        return {llvm::ConstantInt::get(ctx_, cf->getValueAPF().bitcastToAPInt()),
                                node.target_type};
                    }
                } else if (src_k == TypeKind::U64 && dst_k == TypeKind::F64) {
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(ov.val)) {
                        return {llvm::ConstantFP::get(
                                    ctx_, llvm::APFloat(llvm::APFloat::IEEEdouble(), ci->getValue())),
                                node.target_type};
                    }
                } else if (src_k == TypeKind::F32 && dst_k == TypeKind::U32) {
                    if (auto* cf = llvm::dyn_cast<llvm::ConstantFP>(ov.val)) {
                        return {llvm::ConstantInt::get(ctx_, cf->getValueAPF().bitcastToAPInt()),
                                node.target_type};
                    }
                } else if (src_k == TypeKind::U32 && dst_k == TypeKind::F32) {
                    if (auto* ci = llvm::dyn_cast<llvm::ConstantInt>(ov.val)) {
                        return {llvm::ConstantFP::get(
                                    ctx_, llvm::APFloat(llvm::APFloat::IEEEsingle(), ci->getValue())),
                                node.target_type};
                    }
                }
                set_error("Unsupported BitCast in global constant initializer");
                return {};
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                auto dit = struct_decls_.find(node.type_name);
                llvm::StructType* sty = lower_struct_type(node.type_name);
                if (dit == struct_decls_.end() || sty == nullptr) {
                    set_error("Unknown struct in global constant initializer: " +
                              node.type_name);
                    return {};
                }
                const StructDecl& sd = *dit->second;
                std::vector<llvm::Constant*> fields(sty->getNumElements(), nullptr);
                for (unsigned idx = 0; idx < sty->getNumElements(); ++idx) {
                    fields[idx] = llvm::Constant::getNullValue(sty->getElementType(idx));
                }
                if (!sd.fields.empty()) {
                    for (size_t i = 0; i < sd.fields.size() && i < node.field_values.size();
                         ++i) {
                        ConstTypedVal fv = lower_const_init_ssa(node.field_values[i], depth + 1);
                        if (fv.val == nullptr) {
                            return {};
                        }
                        const unsigned llvm_idx = struct_field_llvm_index(node.type_name, i);
                        if (llvm_idx < fields.size()) {
                            fields[llvm_idx] = const_to_mem(fv.val, sd.fields[i].type);
                        }
                    }
                }
                return {llvm::ConstantStruct::get(sty, fields),
                        TelosType::make_struct(node.type_name)};
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                auto eit = enum_decls_.find(node.enum_name);
                llvm::StructType* ety = lower_enum_type(node.enum_name);
                if (eit == enum_decls_.end() || ety == nullptr) {
                    set_error("Unknown enum in global constant initializer: " +
                              node.enum_name);
                    return {};
                }
                int32_t v_idx = -1;
                const EnumDecl& ed = *eit->second;
                for (size_t i = 0; i < ed.variants.size(); ++i) {
                    if (ed.variants[i].name == node.variant_name) {
                        v_idx = static_cast<int32_t>(i);
                        break;
                    }
                }
                if (v_idx < 0) {
                    set_error("Unknown enum variant in global constant initializer: " +
                              node.variant_name);
                    return {};
                }
                llvm::Constant* payload_c = nullptr;
                if (node.payload != nullptr) {
                    ConstTypedVal pv = lower_const_init_ssa(*node.payload, depth + 1);
                    if (pv.val == nullptr) {
                        return {};
                    }
                    const TelosType& p_ty =
                        ed.variants[static_cast<size_t>(v_idx)].payload.has_value()
                            ? *ed.variants[static_cast<size_t>(v_idx)].payload
                            : pv.type;
                    payload_c = const_to_mem(pv.val, p_ty);
                }
                llvm::Constant* packed = pack_const_tagged_union(ety, v_idx, payload_c);
                return {packed, TelosType::make_enum(node.enum_name)};
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                constexpr bool is_ok = std::is_same_v<T, Expr::OkExpr>;
                if (!node.value) {
                    set_error("Null payload in global Result constant initializer");
                    return {};
                }
                llvm::StructType* rty = lower_result_type(node.ok_type, node.err_type);
                if (rty == nullptr) {
                    return {};
                }
                ConstTypedVal pv = lower_const_init_ssa(*node.value, depth + 1);
                if (pv.val == nullptr) {
                    return {};
                }
                const TelosType& p_ty = is_ok ? node.ok_type : node.err_type;
                llvm::Constant* packed =
                    pack_const_tagged_union(rty, is_ok ? 0 : 1, const_to_mem(pv.val, p_ty));
                return {packed, TelosType::make_result(node.ok_type, node.err_type)};
            } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                llvm::ArrayType* cv_ty = lower_condvar_type();
                if (cv_ty == nullptr) {
                    return {};
                }
                return {llvm::ConstantAggregateZero::get(cv_ty), TelosType::make_condvar()};
            } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                return {llvm::ConstantPointerNull::get(llvm::PointerType::getUnqual(ctx_)),
                        node.fn_ptr_type};
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                auto it = callee_map_.find(node.callee_id);
                if (it == callee_map_.end()) {
                    set_error("Unknown function in global FnAddr initializer: " + node.callee_id);
                    return {};
                }
                return {it->second, TelosType::make_fn_ptr({}, TelosType{TypeKind::Void})};
            } else {
                set_error("Unsupported expression in global constant initializer");
                return {};
            }
        },
        expr.node);
}

llvm::Constant* ModuleLowerer::lower_const_init(const Expr& expr, const TelosType& expected_type) {
    ConstTypedVal cv = lower_const_init_ssa(expr, 0);
    if (cv.val == nullptr) {
        return nullptr;
    }
    return const_to_mem(cv.val, expected_type);
}

llvm::Value* ModuleLowerer::pack_value_for_abi(llvm::Value* mem_val,
                                const ArgOrRetAbi& abi,
                                llvm::Function* cur_fn,
                                const std::string& label) {
    if (abi.kind == AbiKind::Direct || abi.kind == AbiKind::DirectSlice) {
        return mem_val;
    }
    llvm::AllocaInst* tmp = create_entry_alloca(cur_fn, abi.mem_ty, label + ".abi");
    tmp->setAlignment(abi.align);
    tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(abi.mem_ty), tmp));
    tag(builder_.CreateStore(mem_val, tmp));
    const llvm::Align safe_align(std::min<uint64_t>(abi.align.value(), 8));

    if (abi.kind == AbiKind::ByVal) {
        return tmp;
    }
    if (abi.kind == AbiKind::CoerceInt) {
        return tag(builder_.CreateAlignedLoad(abi.abi_ty, tmp, safe_align, label + ".coerce"));
    }
    if (abi.kind == AbiKind::CoercePair) {
        llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
        llvm::Type* lo_ty = abi.lo_ty != nullptr ? abi.lo_ty : i64_ty;
        llvm::Value* lo = tag(builder_.CreateAlignedLoad(lo_ty, tmp, safe_align, label + ".lo"));
        llvm::Value* hi_ptr = tag(builder_.CreateInBoundsGEP(
            llvm::Type::getInt8Ty(ctx_),
            tmp,
            llvm::ConstantInt::get(i64_ty, 8),
            label + ".hi.ptr"));
        llvm::Value* hi =
            tag(builder_.CreateAlignedLoad(abi.hi_ty, hi_ptr, safe_align, label + ".hi"));
        llvm::Value* pair = llvm::PoisonValue::get(abi.abi_ty);
        pair = tag(builder_.CreateInsertValue(pair, lo, {0}, label + ".p0"));
        pair = tag(builder_.CreateInsertValue(pair, hi, {1}, label + ".p1"));
        return pair;
    }
    return mem_val;
}

llvm::Value* ModuleLowerer::unpack_value_from_abi(llvm::Value* abi_val,
                                   const ArgOrRetAbi& abi,
                                   llvm::Function* cur_fn,
                                   const std::string& label) {
    if (abi.kind == AbiKind::Direct || abi.kind == AbiKind::DirectSlice) {
        return abi_val;
    }
    if (abi.kind == AbiKind::ByVal) {
        return tag(builder_.CreateAlignedLoad(abi.mem_ty, abi_val, abi.align, label + ".byval"));
    }
    llvm::AllocaInst* tmp = create_entry_alloca(cur_fn, abi.mem_ty, label + ".unpack");
    tmp->setAlignment(abi.align);
    const llvm::Align safe_align(std::min<uint64_t>(abi.align.value(), 8));

    if (abi.kind == AbiKind::CoerceInt) {
        tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(abi.mem_ty), tmp));
        tag(builder_.CreateAlignedStore(abi_val, tmp, safe_align));
        return tag(builder_.CreateLoad(abi.mem_ty, tmp, label + ".val"));
    }
    if (abi.kind == AbiKind::CoercePair) {
        llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
        tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(abi.mem_ty), tmp));
        llvm::Value* lo = tag(builder_.CreateExtractValue(abi_val, {0}, label + ".lo"));
        llvm::Value* hi = tag(builder_.CreateExtractValue(abi_val, {1}, label + ".hi"));
        tag(builder_.CreateAlignedStore(lo, tmp, safe_align));
        llvm::Value* hi_ptr = tag(builder_.CreateInBoundsGEP(
            llvm::Type::getInt8Ty(ctx_),
            tmp,
            llvm::ConstantInt::get(i64_ty, 8),
            label + ".hi.ptr"));
        tag(builder_.CreateAlignedStore(hi, hi_ptr, safe_align));
        return tag(builder_.CreateLoad(abi.mem_ty, tmp, label + ".val"));
    }
    return abi_val;
}

}  // namespace telos::codegen_detail
