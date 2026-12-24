#pragma once

#include "telos/llvm_codegen.hpp"

#include "codegen_internal.hpp"
#include "telos/codec.hpp"

#include <llvm/IR/Attributes.h>
#include <llvm/IR/BasicBlock.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DataLayout.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Metadata.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Type.h>
#include <llvm/Support/Alignment.h>
#include <llvm/Support/AtomicOrdering.h>

#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace telos::codegen_detail {

// ============================================================================
// Shared JIT Test Thunk & Concrete Literal Helpers (implemented in llvm_driver.cpp)
// ============================================================================

struct ThunkSpec {
    std::string thunk_name;
    std::string target_fn_id;
    std::vector<Expr> args;
};

struct ConcreteValue {
    TypeKind kind = TypeKind::Void;
    bool bool_val = false;
    int32_t i32_val = 0;
    int64_t i64_val = 0;
    uint8_t u8_val = 0;
    uint32_t u32_val = 0;
    uint64_t u64_val = 0;
    float f32_val = 0.0f;
    double f64_val = 0.0;
    std::string str_val;
    bool str_is_null = false;
};

std::optional<ConcreteValue> eval_test_literal_concrete(const Expr& expr, TelosType expected_type);

// ============================================================================
// Shared Scalar / Type-Trait Helpers
// ============================================================================

constexpr bool is_signed_int_kind(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64;
}

constexpr bool is_unsigned_int_kind(TypeKind k) noexcept {
    return k == TypeKind::U8 || k == TypeKind::U32 || k == TypeKind::U64;
}

constexpr bool is_float_kind(TypeKind k) noexcept {
    return k == TypeKind::F32 || k == TypeKind::F64;
}

// Implemented in llvm_abi.cpp
bool type_contains_pointer(const TelosType& t,
                           const std::unordered_map<std::string, const StructDecl*>& structs,
                           const std::unordered_map<std::string, const EnumDecl*>& enums,
                           uint32_t depth = 0);
bool type_needs_drop_impl(const TelosType& t,
                          const std::unordered_map<std::string, const StructDecl*>& structs,
                          const std::unordered_map<std::string, const EnumDecl*>& enums,
                          std::unordered_set<std::string>& visited);
bool type_contains_mutable_or_drop(const TelosType& t,
                                   const std::unordered_map<std::string, const StructDecl*>& structs,
                                   const std::unordered_map<std::string, const EnumDecl*>& enums);
bool type_contains_interior_mutability(
    const TelosType& t,
    const std::unordered_map<std::string, const StructDecl*>& structs,
    const std::unordered_map<std::string, const EnumDecl*>& enums);
llvm::AtomicOrdering to_llvm_ordering(MemoryOrder ord) noexcept;

struct CallGraphFacts {
    std::unordered_set<std::string> cyclic_fn_ids;
    std::unordered_set<std::string> calls_extern_fn_ids;
    std::unordered_set<std::string> reaches_unproved_while_fn_ids;
    std::unordered_set<std::string> touches_mutex_fn_ids;
};

// Implemented in llvm_lower.cpp
CallGraphFacts compute_module_call_graph_facts(
    const TelosModule& mod,
    const std::unordered_map<std::string, const StructDecl*>& structs,
    const std::unordered_map<std::string, const EnumDecl*>& enums,
    const std::unordered_set<std::string>& loops_proved_fn_ids,
    const ImportedSymbolTable* imports,
    const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints);

// ============================================================================
// ModuleLowerer (methods partitioned across llvm_abi.cpp & llvm_lower.cpp)
// ============================================================================

class ModuleLowerer {
public:
    struct LowerResult {
        bool ok = false;
        std::unique_ptr<llvm::Module> module;
        std::unordered_map<std::string, std::string> fn_id_to_llvm_name;
        std::string error;
    };

    ModuleLowerer(const VerifiedTelosModule& verified,
                  llvm::LLVMContext& ctx,
                  const std::string& target_triple,
                  const std::string& cpu,
                  const llvm::DataLayout& data_layout,
                  bool emit_node_metadata,
                  std::optional<std::string_view> force_external_fn_id = std::nullopt,
                  std::span<const ThunkSpec> thunks = {},
                  const ImportedSymbolTable* imports = nullptr,
                  const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints =
                      nullptr,
                  bool multimodule_mode = false);

    LowerResult run();

private:
    enum class AbiKind : uint8_t {
        Direct,
        DirectSlice,
        CoerceInt,
        CoercePair,
        ByVal,
        SRet,
    };

    struct ArgOrRetAbi {
        AbiKind kind = AbiKind::Direct;
        TelosType telos_type{};
        llvm::Type* mem_ty = nullptr;
        llvm::Type* abi_ty = nullptr;
        llvm::Type* lo_ty = nullptr;
        llvm::Type* hi_ty = nullptr;
        uint64_t size = 0;
        llvm::Align align{1};
    };

    struct FnAbi {
        ArgOrRetAbi ret;
        std::vector<ArgOrRetAbi> params;
    };

    struct VarSlot {
        llvm::AllocaInst* alloca = nullptr;
        llvm::Type* llvm_type = nullptr;
        TelosType telos_type{};
        llvm::AllocaInst* live_flag = nullptr;  // i8 entry-block alloca (1 = live, 0 = moved/uninit)
    };

    struct DropSlot {
        std::string var_name;
        TelosType type{};
        llvm::AllocaInst* val_alloca = nullptr;
        llvm::AllocaInst* live_flag = nullptr;
        size_t scope_depth = 0;
    };

    struct TempDropSlot {
        TelosType type{};
        llvm::AllocaInst* val_alloca = nullptr;
        llvm::AllocaInst* live_flag = nullptr;  // entry-block i8 alloca, zeroed in entry block
        size_t scope_depth = 0;
    };

    struct GlobalSlot {
        llvm::GlobalVariable* gv = nullptr;
        llvm::Type* llvm_type = nullptr;
        TelosType telos_type{};
    };

    struct ActiveUnlock {
        llvm::Value* mtx_ptr = nullptr;
        size_t scope_depth = 0;
        const char* unlock_fn = "pthread_mutex_unlock";
    };

    struct ArcCtrlLayout {
        llvm::StructType* ctrl_ty = nullptr;
        unsigned payload_idx = 1;
        uint64_t align = 8;
    };

    struct PlacePtr {
        llvm::Value* ptr = nullptr;
        TelosType pointee_type{};
        llvm::AllocaInst* owner_alloca = nullptr;
        llvm::AllocaInst* owner_live_flag = nullptr;
        TelosType owner_type{};
        bool rooted_in_borrow = false;
    };

    struct SyncTarget {
        llvm::Value* ptr = nullptr;
        TelosType elem_type{};
    };

    struct ConstTypedVal {
        llvm::Constant* val = nullptr;
        TelosType type{};
    };

    struct TypedValue {
        llvm::Value* val = nullptr;
        TelosType type{};
        llvm::AllocaInst* owner_alloca = nullptr;
        llvm::AllocaInst* owner_live_flag = nullptr;
        TelosType owner_type{};
        llvm::Value* place_ptr = nullptr;
        bool is_projected = false;
        bool rooted_in_borrow = false;
    };

    enum class EightbyteClass : uint8_t {
        NoClass,
        Integer,
        Sse,
    };

    struct EightbyteInfo {
        EightbyteClass cls = EightbyteClass::NoClass;
        bool has_f64 = false;
        bool has_f32_lo = false;
        bool has_f32_hi = false;
    };

    using ScopeMap = std::unordered_map<std::string, VarSlot>;
    using ScopeStack = std::vector<ScopeMap>;

    struct MdScopeGuard {
        llvm::MDNode*& slot;
        llvm::MDNode* prev;
        MdScopeGuard(llvm::MDNode*& s, llvm::MDNode* next) : slot(s), prev(s) { slot = next; }
        ~MdScopeGuard() { slot = prev; }
    };

    void set_error(std::string msg) {
        if (error_.empty()) {
            error_ = std::move(msg);
        }
    }

    bool require_x86_64_linux(std::string_view feature) {
        if (!is_x86_64_linux_) {
            set_error(std::string(feature) +
                      " lowering is only supported on x86-64 Linux targets (requested target: '" +
                      target_triple_ + "')");
            return false;
        }
        return true;
    }

    template <typename T>
    T* tag(T* val) {
        if (emit_node_metadata_ && current_md_ != nullptr && val != nullptr) {
            if (auto* inst = llvm::dyn_cast<llvm::Instruction>(val)) {
                inst->setMetadata(telos_node_md_kind_, current_md_);
            }
        }
        return val;
    }

    const VarSlot* lookup_var(const ScopeStack& scopes, const std::string& name) const {
        for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
            if (auto found = it->find(name); found != it->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }

    static constexpr bool needs_zext_abi(TypeKind k) noexcept {
        return k == TypeKind::Bool || k == TypeKind::U8;
    }

    static void merge_eightbyte_class(EightbyteClass& dst, EightbyteClass src) noexcept {
        if (src == EightbyteClass::NoClass || dst == EightbyteClass::Integer) {
            return;
        }
        if (src == EightbyteClass::Integer) {
            dst = EightbyteClass::Integer;
            return;
        }
        if (dst == EightbyteClass::NoClass) {
            dst = src;
        }
    }

    // --- Type Lowering, System V ABI & Const Initializers (llvm_abi.cpp) ---
    bool is_multimodule_mode() const noexcept {
        return multimodule_mode_ || mod_ir_.ir_version >= 5 || imports_ != nullptr;
    }
    std::string canonical_struct_key(const std::string& name) const;
    std::string canonical_enum_key(const std::string& name) const;
    TelosType canonicalize_type(const TelosType& t, uint32_t depth = 0) const;
    bool is_imported_fn_pure_terminating(const std::string& owner_module,
                                         const std::string& fn_id) const;
    bool claim_llvm_symbol(const std::string& llvm_sym_name,
                           const std::string& owner_key,
                           bool& already_declared_out);
    llvm::StructType* build_tagged_union_type(const std::string& llvm_name,
                                              const std::vector<llvm::Type*>& payload_tys);
    llvm::StructType* lower_struct_type(const std::string& name, uint32_t depth = 0);
    unsigned struct_field_llvm_index(const std::string& struct_name, size_t ast_field_idx) const;
    uint64_t effective_type_align(const TelosType& t, uint32_t depth = 0);
    llvm::StructType* lower_enum_type(const std::string& name, uint32_t depth = 0);
    llvm::StructType* lower_result_type(const TelosType& ok_t,
                                        const TelosType& err_t,
                                        uint32_t depth = 0);
    llvm::StructType* lower_slice_type(const TelosType& elem_t);
    llvm::StructType* lower_mut_slice_type(const TelosType& elem_t);
    llvm::StructType* lower_buf_type(const TelosType& elem_t);
    llvm::StructType* lower_vec_type(const TelosType& elem_t);
    llvm::StructType* lower_arena_type();
    llvm::StructType* lower_mutex_type(const TelosType& elem_t, uint32_t depth = 0);
    llvm::ArrayType* lower_condvar_type();
    llvm::StructType* lower_rwlock_type(const TelosType& elem_t, uint32_t depth = 0);
    ArcCtrlLayout lower_arc_ctrl_type(const TelosType& elem_t, uint32_t depth = 0);
    llvm::StructType* lower_thread_handle_type(const TelosType& ret_t);
    llvm::Type* lower_mem_type(const TelosType& t, uint32_t depth = 0);
    llvm::Type* lower_ssa_type(const TelosType& t, uint32_t depth = 0);
    llvm::Value* to_mem_value(llvm::Value* ssa_val, const TelosType& t);
    llvm::Value* from_mem_value(llvm::Value* mem_val, const TelosType& t);
    bool lower_declared_types();

    bool classify_eightbytes(const TelosType& t,
                             uint64_t base_offset,
                             EightbyteInfo eb[2],
                             uint32_t depth = 0);
    llvm::Type* eightbyte_to_llvm_type(const EightbyteInfo& eb, uint64_t eb_bytes);
    std::optional<FnAbi> compute_fn_abi(const std::vector<ParamDecl>& params,
                                        const TelosType& ret_type,
                                        bool is_c_abi_boundary,
                                        std::string_view fn_name);
    llvm::FunctionType* make_llvm_fn_type(const FnAbi& abi);
    void attach_abi_param_ret_attrs(llvm::Function* fn, const FnAbi& abi, bool is_extern);
    llvm::Value* pack_value_for_abi(llvm::Value* mem_val,
                                    const ArgOrRetAbi& abi,
                                    llvm::Function* cur_fn,
                                    const std::string& label);
    llvm::Value* unpack_value_from_abi(llvm::Value* abi_val,
                                       const ArgOrRetAbi& abi,
                                       llvm::Function* cur_fn,
                                       const std::string& label);

    llvm::Constant* const_to_mem(llvm::Constant* c, const TelosType& t);
    bool serialize_const_bytes(llvm::Constant* c, std::vector<uint8_t>& buf, uint64_t offset);
    llvm::Constant* pack_const_tagged_union(llvm::StructType* union_ty,
                                            int32_t tag_idx,
                                            llvm::Constant* payload_mem);
    ConstTypedVal lower_const_init_ssa(const Expr& expr, uint32_t depth = 0);
    llvm::Constant* lower_const_init(const Expr& expr, const TelosType& expected_type);

    // --- Metadata, Declarations, RAII, Concurrency & Body Lowering (llvm_lower.cpp) ---
    llvm::MDNode* make_node_md(insight::NodeId nid);
    llvm::MDNode* md_for_path(const std::string& json_path, llvm::MDNode* fallback);
    llvm::AllocaInst* create_entry_alloca(llvm::Function* fn,
                                          llvm::Type* ty,
                                          const std::string& name);

    bool declare_globals();
    bool declare_externs();
    bool declare_functions();
    llvm::GlobalVariable* intern_string_literal(const std::string& val);

    llvm::Function* get_or_declare_malloc();
    llvm::Function* get_or_declare_realloc();
    llvm::Function* get_or_declare_posix_memalign();
    llvm::Function* get_or_declare_free();
    llvm::Function* get_or_declare_memmove();
    llvm::Function* get_or_declare_strlen();
    llvm::Function* get_or_declare_memcmp();
    llvm::Function* get_or_declare_memchr();
    llvm::Function* get_or_declare_nanosleep();
    llvm::Function* get_or_declare_errno_location();
    llvm::Function* get_or_declare_sched_yield();
    llvm::Function* get_or_declare_sysconf();
    llvm::Function* get_or_declare_pthread_mutex_op(const char* name);
    llvm::Function* get_or_declare_pthread_cond_wait();
    llvm::Function* get_or_declare_pthread_cond_timedwait();
    llvm::Function* get_or_declare_clock_gettime();
    llvm::Function* get_or_declare_pthread_create();
    llvm::Function* get_or_declare_pthread_join();

    bool type_needs_drop(const TelosType& t) const;
    llvm::Function* get_or_emit_drop_fn(const TelosType& ty);
    void emit_drop_value(llvm::Value* val_ptr,
                         const TelosType& ty,
                         llvm::Function* cur_fn,
                         uint32_t depth = 0);
    void emit_drop_value_inline(llvm::Value* val_ptr,
                                const TelosType& ty,
                                llvm::Function* cur_fn,
                                uint32_t depth = 0);
    void emit_drop_slot_ptr(llvm::AllocaInst* val_alloca,
                            llvm::AllocaInst* live_flag,
                            const TelosType& ty,
                            llvm::Function* cur_fn,
                            const std::string& label);
    void emit_scope_drops(size_t target_depth, llvm::Function* cur_fn, bool pop_slots);
    void emit_return_cleanup(llvm::Function* cur_fn, size_t num_scopes);
    llvm::AllocaInst* register_drop_slot(const std::string& var_name,
                                         const TelosType& ty,
                                         llvm::AllocaInst* val_alloca,
                                         llvm::Function* cur_fn,
                                         size_t scope_depth,
                                         bool initially_live);
    llvm::AllocaInst* create_entry_zeroed_flag(llvm::Function* fn, const std::string& name);
    TypedValue finalize_rvalue(llvm::Value* val,
                               TelosType ty,
                               llvm::Function* cur_fn,
                               bool allow_move,
                               const char* label,
                               size_t scope_depth);
    void flush_temp_drops(size_t mark, llvm::Function* cur_fn);
    void emit_partial_move_cleanup(llvm::Value* leaf_place_ptr,
                                   llvm::Type* leaf_mem_ty,
                                   llvm::AllocaInst* owner_alloca,
                                   llvm::AllocaInst* owner_live_flag,
                                   const TelosType& owner_type,
                                   llvm::Function* cur_fn);

    bool find_struct_field(const std::string& struct_name,
                           const std::string& field_name,
                           unsigned& field_idx_out,
                           TelosType& field_type_out);
    llvm::Value* load_slice_or_buf_value(const TypedValue& sv,
                                         const TelosType*& elem_out,
                                         const char* op_name);
    static bool is_addressable_place_expr(const Expr& e, uint32_t depth = 0) noexcept;
    PlacePtr lower_place_ptr(const Expr& expr,
                             llvm::Function* cur_fn,
                             const ScopeStack& scopes,
                             uint32_t depth);
    SyncTarget lower_sync_target_ptr(const Expr& expr,
                                     TypeKind expected_kind,
                                     const char* op_name,
                                     llvm::Function* cur_fn,
                                     const ScopeStack& scopes,
                                     uint32_t depth);
    SyncTarget lower_mutex_ptr(const Expr& expr,
                               llvm::Function* cur_fn,
                               const ScopeStack& scopes,
                               uint32_t depth);
    SyncTarget lower_rwlock_ptr(const Expr& expr,
                                llvm::Function* cur_fn,
                                const ScopeStack& scopes,
                                uint32_t depth);
    llvm::Value* lower_condvar_ptr(const Expr& expr,
                                   llvm::Function* cur_fn,
                                   const ScopeStack& scopes,
                                   uint32_t depth);
    SyncTarget lower_atomic_ptr(const Expr& expr,
                                llvm::Function* cur_fn,
                                const ScopeStack& scopes,
                                uint32_t depth);

    TypedValue lower_expr(const Expr& expr,
                          llvm::Function* cur_fn,
                          const ScopeStack& scopes,
                          uint32_t depth,
                          bool allow_move = true);
    bool emit_abi_return(llvm::Value* rv, llvm::Function* cur_fn);
    bool lower_stmt_list(const std::vector<Stmt>& stmts,
                         const std::string& base_path,
                         llvm::Function* cur_fn,
                         llvm::MDNode* fn_md,
                         ScopeStack& scopes,
                         uint32_t depth);
    bool is_pure_assume_expr(const Expr& expr, const ScopeStack& scopes, uint32_t depth = 0) const noexcept;
    void emit_requires_assumptions(const FuncDecl& fn_decl,
                                   llvm::Function* fn,
                                   const ScopeStack& scopes);
    bool lower_function_bodies();
    llvm::Value* lower_test_literal(const Expr& expr, TelosType expected_type);
    bool emit_test_thunks();

    const VerifiedTelosModule& verified_;
    const TelosModule& mod_ir_;
    const ImportedSymbolTable* imports_ = nullptr;
    const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints_ = nullptr;
    bool multimodule_mode_ = false;
    llvm::LLVMContext& ctx_;
    llvm::IRBuilder<> builder_;
    std::string cpu_;
    bool emit_node_metadata_ = true;
    std::optional<std::string_view> force_external_fn_id_;
    std::span<const ThunkSpec> thunks_;
    std::string target_triple_;
    bool is_x86_64_sysv_ = false;
    bool is_x86_64_linux_ = false;

    std::unordered_map<std::string, const StructDecl*> struct_decls_;
    std::unordered_map<std::string, const EnumDecl*> enum_decls_;
    std::unordered_map<std::string, std::string> struct_alias_to_canon_;
    std::unordered_map<std::string, std::string> enum_alias_to_canon_;
    std::unordered_map<std::string, llvm::StructType*> struct_types_;
    std::unordered_map<std::string, std::vector<unsigned>> struct_field_llvm_indices_;
    std::unordered_map<std::string, uint64_t> struct_effective_align_;
    std::unordered_map<std::string, llvm::StructType*> enum_types_;
    std::unordered_map<std::string, llvm::StructType*> result_types_;
    std::unordered_map<std::string, llvm::StructType*> slice_types_;
    llvm::StructType* arena_type_ = nullptr;
    std::unordered_map<std::string, llvm::StructType*> mutex_types_;
    std::unordered_map<std::string, llvm::StructType*> rwlock_types_;
    std::unordered_map<std::string, ArcCtrlLayout> arc_ctrl_types_;
    std::unordered_map<std::string, llvm::StructType*> thread_handle_types_;
    std::unordered_map<std::string, GlobalSlot> global_ptrs_;

    std::unordered_set<std::string> overflow_proved_fn_ids_;
    std::unordered_set<std::string> loops_proved_fn_ids_;
    std::unordered_set<std::string> cyclic_fn_ids_;
    std::unordered_set<std::string> calls_extern_fn_ids_;
    std::unordered_set<std::string> reaches_unproved_while_fn_ids_;
    std::unordered_set<std::string> touches_mutex_fn_ids_;

    std::string cur_fn_id_;
    const FnAbi* cur_fn_abi_ = nullptr;
    llvm::Argument* cur_sret_arg_ = nullptr;
    bool cur_fn_overflow_proved_ = false;
    std::vector<DropSlot> drop_stack_;
    std::vector<TempDropSlot> temp_drops_;
    std::vector<ActiveUnlock> active_unlocks_;
    std::unordered_map<std::string, llvm::Function*> drop_fns_;
    uint64_t spawn_counter_ = 0;

    unsigned telos_node_md_kind_ = 0;
    llvm::MDNode* current_md_ = nullptr;
    std::unordered_map<std::string, insight::NodeId> json_path_to_node_id_;

    std::unique_ptr<llvm::Module> llvm_mod_;
    std::vector<llvm::Function*> llvm_functions_;
    std::unordered_map<std::string, llvm::Function*> callee_map_;
    std::unordered_map<std::string, FnAbi> callee_abi_;
    std::unordered_map<std::string, std::string> fn_id_to_llvm_name_;
    std::unordered_map<std::string, std::string> claimed_llvm_symbols_;
    std::map<std::string, llvm::GlobalVariable*> string_pool_;
    std::string error_;
};

}  // namespace telos::codegen_detail
