#include "telos/llvm_codegen.hpp"

#include "telos/codec.hpp"

#include <llvm/Analysis/CGSCCPassManager.h>
#include <llvm/Analysis/LoopAnalysisManager.h>
#include <llvm/ExecutionEngine/Orc/ExecutionUtils.h>
#include <llvm/ExecutionEngine/Orc/LLJIT.h>
#include <llvm/ExecutionEngine/Orc/ThreadSafeModule.h>
#include <llvm/IR/Attributes.h>
#include <llvm/IR/BasicBlock.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/IR/Metadata.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/PassManager.h>
#include <llvm/IR/Type.h>
#include <llvm/IR/Verifier.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Passes/OptimizationLevel.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/CodeGen.h>
#include <llvm/Support/Error.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/Target/TargetOptions.h>
#include <llvm/TargetParser/Host.h>
#include <llvm/TargetParser/Triple.h>

#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <span>
#include <sstream>
#include <string>
#include <string_view>
#include <sys/types.h>
#include <sys/wait.h>
#include <type_traits>
#include <unistd.h>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

namespace {

void init_llvm_targets_once() {
    static std::once_flag init_flag;
    std::call_once(init_flag, []() {
        llvm::InitializeAllTargetInfos();
        llvm::InitializeAllTargets();
        llvm::InitializeAllTargetMCs();
        llvm::InitializeAllAsmPrinters();
        llvm::InitializeAllAsmParsers();
    });
}

struct TargetSetup {
    bool ok = false;
    std::string triple;
    std::string cpu;
    std::unique_ptr<llvm::TargetMachine> tm;
    std::string error;
};

TargetSetup create_target_machine(const CodegenOptions& opts,
                                  const std::string& override_triple = {}) {
    init_llvm_targets_once();

    TargetSetup setup;
    if (!override_triple.empty()) {
        setup.triple = override_triple;
    } else if (!opts.target_triple.empty()) {
        setup.triple = opts.target_triple;
    } else {
        setup.triple = llvm::sys::getDefaultTargetTriple();
    }

    const llvm::Triple parsed_triple(setup.triple);
    if (!opts.cpu.empty()) {
        setup.cpu = opts.cpu;
    } else if (parsed_triple.getArch() == llvm::Triple::x86_64) {
        setup.cpu = "x86-64";
    } else {
        setup.cpu = "generic";
    }

    std::string lookup_err;
    const llvm::Target* target = llvm::TargetRegistry::lookupTarget(setup.triple, lookup_err);
    if (target == nullptr) {
        setup.error = "Unsupported target triple '" + setup.triple + "': " + lookup_err;
        return setup;
    }

    llvm::TargetOptions topts;
    llvm::CodeGenOptLevel cg_opt = llvm::CodeGenOptLevel::None;
    switch (opts.opt_level) {
        case OptLevel::O0:
            cg_opt = llvm::CodeGenOptLevel::None;
            break;
        case OptLevel::O2:
            cg_opt = llvm::CodeGenOptLevel::Default;
            break;
        case OptLevel::O3:
            cg_opt = llvm::CodeGenOptLevel::Aggressive;
            break;
    }

    setup.tm.reset(target->createTargetMachine(
        setup.triple,
        setup.cpu,
        "",
        topts,
        llvm::Reloc::PIC_,
        llvm::CodeModel::Small,
        cg_opt));
    if (!setup.tm) {
        setup.error = "Failed to create TargetMachine for triple '" + setup.triple +
                      "' cpu '" + setup.cpu + "'";
        return setup;
    }

    setup.ok = true;
    return setup;
}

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
    std::string str_val;
    bool str_is_null = false;
};

std::optional<ConcreteValue> eval_test_literal_concrete(const Expr& expr, TelosType expected_type) {
    if (const auto* lit_b = std::get_if<Expr::LitBool>(&expr.node)) {
        if (expected_type.kind != TypeKind::Bool) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::Bool;
        v.bool_val = lit_b->value;
        return v;
    }
    if (const auto* lit_i32 = std::get_if<Expr::LitI32>(&expr.node)) {
        if (expected_type.kind == TypeKind::I32) {
            ConcreteValue v;
            v.kind = TypeKind::I32;
            v.i32_val = lit_i32->value;
            return v;
        }
        if (expected_type.kind == TypeKind::U8) {
            if (lit_i32->value < 0 || lit_i32->value > 255) {
                return std::nullopt;
            }
            ConcreteValue v;
            v.kind = TypeKind::U8;
            v.u8_val = static_cast<uint8_t>(lit_i32->value);
            return v;
        }
        return std::nullopt;
    }
    if (const auto* lit_i64 = std::get_if<Expr::LitI64>(&expr.node)) {
        if (expected_type.kind != TypeKind::I64) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::I64;
        v.i64_val = lit_i64->value;
        return v;
    }
    if (const auto* lit_s = std::get_if<Expr::LitStrZ>(&expr.node)) {
        if (expected_type.kind != TypeKind::StrZ) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::StrZ;
        v.str_val = lit_s->value;
        return v;
    }
    if (const auto* unary = std::get_if<Expr::Unary>(&expr.node)) {
        if (unary->op == UnaryOp::Neg && unary->operand != nullptr) {
            if (const auto* inner_i32 = std::get_if<Expr::LitI32>(&unary->operand->node)) {
                if (expected_type.kind != TypeKind::I32) {
                    return std::nullopt;
                }
                ConcreteValue v;
                v.kind = TypeKind::I32;
                v.i32_val = static_cast<int32_t>(0u - static_cast<uint32_t>(inner_i32->value));
                return v;
            }
            if (const auto* inner_i64 = std::get_if<Expr::LitI64>(&unary->operand->node)) {
                if (expected_type.kind != TypeKind::I64) {
                    return std::nullopt;
                }
                ConcreteValue v;
                v.kind = TypeKind::I64;
                v.i64_val = static_cast<int64_t>(0ULL - static_cast<uint64_t>(inner_i64->value));
                return v;
            }
        }
    }
    return std::nullopt;
}

std::string format_concrete_value(const ConcreteValue& v) {
    switch (v.kind) {
        case TypeKind::Void:
            return "void";
        case TypeKind::Bool:
            return v.bool_val ? "true" : "false";
        case TypeKind::I32:
            return std::to_string(v.i32_val);
        case TypeKind::I64:
            return std::to_string(v.i64_val);
        case TypeKind::U8:
            return std::to_string(static_cast<unsigned>(v.u8_val));
        case TypeKind::StrZ:
            return v.str_is_null ? "<null>" : v.str_val;
        default:
            return "<unsupported>";
    }
}

bool concrete_values_equal(const ConcreteValue& a, const ConcreteValue& b) noexcept {
    if (a.kind != b.kind) {
        return false;
    }
    switch (a.kind) {
        case TypeKind::Void:
            return true;
        case TypeKind::Bool:
            return a.bool_val == b.bool_val;
        case TypeKind::I32:
            return a.i32_val == b.i32_val;
        case TypeKind::I64:
            return a.i64_val == b.i64_val;
        case TypeKind::U8:
            return a.u8_val == b.u8_val;
        case TypeKind::StrZ:
            return !a.str_is_null && !b.str_is_null && a.str_val == b.str_val;
        default:
            return false;
    }
}

const TelosType& unwrap_own(const TelosType& t) noexcept {
    const TelosType* cur = &t;
    while (cur->kind == TypeKind::Own && cur->elem != nullptr) {
        cur = cur->elem.get();
    }
    return *cur;
}

bool is_aggregate_telos_type(const TelosType& t) noexcept {
    const TypeKind k = unwrap_own(t).kind;
    return k == TypeKind::Struct || k == TypeKind::Enum ||
           k == TypeKind::Result || k == TypeKind::Slice;
}

std::string c_mangle_type(const TelosType& t, uint32_t depth = 0) {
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
        case TypeKind::StrZ:
            return "str_z";
        case TypeKind::Struct:
        case TypeKind::Enum:
        case TypeKind::Handle:
            return t.name;
        case TypeKind::Own:
            return t.elem ? c_mangle_type(*t.elem, depth + 1) : std::string("void");
        case TypeKind::Slice:
            return "slice_" + (t.elem ? c_mangle_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::Result:
            return "result_" +
                   (t.elem ? c_mangle_type(*t.elem, depth + 1) : std::string("void")) + "_" +
                   (t.err_type ? c_mangle_type(*t.err_type, depth + 1) : std::string("void"));
        case TypeKind::Ref:
            return "ref_" + (t.elem ? c_mangle_type(*t.elem, depth + 1) : std::string("void"));
        case TypeKind::MutRef:
            return "mut_ref_" + (t.elem ? c_mangle_type(*t.elem, depth + 1) : std::string("void"));
    }
    return "void";
}

size_t count_while_in_stmts(const std::vector<Stmt>& stmts) {
    size_t count = 0;
    for (const auto& s : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::While>) {
                    ++count;
                    count += count_while_in_stmts(node.body);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    count += count_while_in_stmts(node.then_body);
                    count += count_while_in_stmts(node.else_body);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    for (const auto& arm : node.arms) {
                        count += count_while_in_stmts(arm.body);
                    }
                }
            },
            s.node);
    }
    return count;
}

void collect_callees_in_expr(const Expr& expr, std::unordered_set<std::string>& out) {
    std::visit(
        [&](const auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.operand) collect_callees_in_expr(*node.operand, out);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) collect_callees_in_expr(*node.lhs, out);
                if (node.rhs) collect_callees_in_expr(*node.rhs, out);
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                out.insert(node.callee_id);
                for (const auto& arg : node.args) {
                    collect_callees_in_expr(arg, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    collect_callees_in_expr(fv, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) collect_callees_in_expr(*node.base, out);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) collect_callees_in_expr(*node.payload, out);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                if (node.value) collect_callees_in_expr(*node.value, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
                if (node.index) collect_callees_in_expr(*node.index, out);
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (node.operand) collect_callees_in_expr(*node.operand, out);
            }
        },
        expr.node);
}

void collect_callees_in_stmts(const std::vector<Stmt>& stmts,
                              std::unordered_set<std::string>& out) {
    for (const auto& s : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    if (node.init.has_value()) collect_callees_in_expr(*node.init, out);
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_callees_in_expr(node.cond, out);
                    collect_callees_in_stmts(node.then_body, out);
                    collect_callees_in_stmts(node.else_body, out);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    collect_callees_in_expr(node.cond, out);
                    collect_callees_in_stmts(node.body, out);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    if (node.value.has_value()) collect_callees_in_expr(*node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    collect_callees_in_expr(node.expr, out);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_callees_in_expr(node.scrutinee, out);
                    for (const auto& arm : node.arms) {
                        collect_callees_in_stmts(arm.body, out);
                    }
                }
            },
            s.node);
    }
}

void compute_call_graph_facts(const TelosModule& mod,
                              std::unordered_set<std::string>& cyclic_fn_ids,
                              std::unordered_set<std::string>& calls_extern_fn_ids,
                              std::unordered_set<std::string>& reaches_while_fn_ids) {
    std::unordered_set<std::string> extern_ids;
    extern_ids.reserve(mod.externs.size());
    for (const auto& ext : mod.externs) {
        extern_ids.insert(ext.id);
    }

    std::unordered_set<std::string> local_while_fn_ids;
    std::unordered_map<std::string, std::unordered_set<std::string>> adj;
    adj.reserve(mod.functions.size());
    for (const auto& fn : mod.functions) {
        if (count_while_in_stmts(fn.body) > 0) {
            local_while_fn_ids.insert(fn.id);
        }
        std::unordered_set<std::string> callees;
        collect_callees_in_stmts(fn.body, callees);
        adj.emplace(fn.id, std::move(callees));
    }

    // For each function, DFS to see if it can reach a cycle, an extern call, or a while loop.
    for (const auto& fn : mod.functions) {
        std::unordered_set<std::string> visited;
        std::unordered_set<std::string> on_stack;
        bool reaches_cycle = false;
        bool reaches_extern = false;
        bool reaches_while = false;

        auto dfs = [&](auto& self, const std::string& cur) -> void {
            if (extern_ids.contains(cur)) {
                reaches_extern = true;
                return;
            }
            if (on_stack.contains(cur)) {
                reaches_cycle = true;
                return;
            }
            if (!visited.insert(cur).second) {
                return;
            }
            if (local_while_fn_ids.contains(cur)) {
                reaches_while = true;
            }
            on_stack.insert(cur);
            if (auto it = adj.find(cur); it != adj.end()) {
                for (const auto& next : it->second) {
                    self(self, next);
                }
            }
            on_stack.erase(cur);
        };

        dfs(dfs, fn.id);
        if (reaches_cycle) {
            cyclic_fn_ids.insert(fn.id);
        }
        if (reaches_extern) {
            calls_extern_fn_ids.insert(fn.id);
        }
        if (reaches_while) {
            reaches_while_fn_ids.insert(fn.id);
        }
    }
}

bool type_contains_pointer(const TelosType& t,
                           const std::unordered_map<std::string, const StructDecl*>& structs,
                           const std::unordered_map<std::string, const EnumDecl*>& enums,
                           uint32_t depth = 0) {
    if (depth > kMaxTypeDepth) {
        return true;
    }
    switch (t.kind) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
            return false;
        case TypeKind::StrZ:
        case TypeKind::Slice:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::Handle:
            return true;
        case TypeKind::Own:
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

class ModuleLowerer {
public:
    ModuleLowerer(const VerifiedTelosModule& verified,
                  llvm::LLVMContext& ctx,
                  const std::string& target_triple,
                  const std::string& cpu,
                  const llvm::DataLayout& data_layout,
                  bool emit_node_metadata,
                  std::optional<std::string_view> force_external_fn_id = std::nullopt,
                  std::span<const ThunkSpec> thunks = {})
        : verified_(verified),
          mod_ir_(verified.module()),
          ctx_(ctx),
          builder_(ctx),
          cpu_(cpu),
          emit_node_metadata_(emit_node_metadata),
          force_external_fn_id_(force_external_fn_id),
          thunks_(thunks) {
        llvm_mod_ = std::make_unique<llvm::Module>(mod_ir_.module_name, ctx_);
        llvm_mod_->setTargetTriple(target_triple);
        llvm_mod_->setDataLayout(data_layout);
        llvm_mod_->setPICLevel(llvm::PICLevel::BigPIC);

        const llvm::Triple parsed_triple(target_triple);
        is_x86_64_sysv_ =
            (parsed_triple.getArch() == llvm::Triple::x86_64 && !parsed_triple.isOSWindows());

        struct_decls_.reserve(mod_ir_.structs.size());
        for (const auto& sd : mod_ir_.structs) {
            struct_decls_.emplace(sd.name, &sd);
        }
        enum_decls_.reserve(mod_ir_.enums.size());
        for (const auto& ed : mod_ir_.enums) {
            enum_decls_.emplace(ed.name, &ed);
        }

        const auto& rep = verified_.report();
        overflow_proved_fn_ids_.reserve(rep.overflow_proved_fn_ids.size());
        for (const auto& id : rep.overflow_proved_fn_ids) {
            overflow_proved_fn_ids_.insert(id);
        }

        for (const auto& fn : mod_ir_.functions) {
            total_module_loops_ += count_while_in_stmts(fn.body);
        }
        compute_call_graph_facts(
            mod_ir_, cyclic_fn_ids_, calls_extern_fn_ids_, reaches_while_fn_ids_);

        if (emit_node_metadata_) {
            telos_node_md_kind_ = ctx_.getMDKindID("telos.node_id");
            for (const auto& [nid, jpath] : verified_.node_id_to_json_path()) {
                auto [it, inserted] = json_path_to_node_id_.emplace(jpath, nid);
                if (!inserted && nid < it->second) {
                    it->second = nid;
                }
            }
        }
    }

    struct LowerResult {
        bool ok = false;
        std::unique_ptr<llvm::Module> module;
        std::unordered_map<std::string, std::string> fn_id_to_llvm_name;
        std::string error;
    };

    LowerResult run() {
        LowerResult res;
        if (!lower_declared_types() || !declare_externs() || !declare_functions() ||
            !lower_function_bodies() || !emit_test_thunks()) {
            res.error = error_;
            return res;
        }

        std::string verify_err;
        llvm::raw_string_ostream verify_os(verify_err);
        if (llvm::verifyModule(*llvm_mod_, &verify_os)) {
            verify_os.flush();
            res.error = "LLVM module verification failed before optimization: " + verify_err;
            return res;
        }

        res.ok = true;
        res.module = std::move(llvm_mod_);
        res.fn_id_to_llvm_name = std::move(fn_id_to_llvm_name_);
        return res;
    }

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
    };

    struct TypedValue {
        llvm::Value* val = nullptr;
        TelosType type{};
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

    llvm::StructType* build_tagged_union_type(const std::string& llvm_name,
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

    llvm::StructType* lower_struct_type(const std::string& name, uint32_t depth = 0) {
        if (auto it = struct_types_.find(name); it != struct_types_.end()) {
            return it->second;
        }
        if (depth > kMaxTypeDepth) {
            set_error("Struct type nesting exceeds kMaxTypeDepth: " + name);
            return nullptr;
        }
        auto decl_it = struct_decls_.find(name);
        if (decl_it == struct_decls_.end()) {
            set_error("Unknown struct type during LLVM lowering: " + name);
            return nullptr;
        }
        const StructDecl& sd = *decl_it->second;
        std::vector<llvm::Type*> field_tys;
        if (sd.fields.empty()) {
            field_tys.push_back(llvm::Type::getInt8Ty(ctx_));
        } else {
            field_tys.reserve(sd.fields.size());
            for (const auto& f : sd.fields) {
                llvm::Type* fty = lower_type(f.type, depth + 1);
                if (fty == nullptr) {
                    return nullptr;
                }
                field_tys.push_back(fty);
            }
        }
        auto* sty = llvm::StructType::create(ctx_, field_tys, "struct." + sd.name);
        struct_types_.emplace(sd.name, sty);
        return sty;
    }

    llvm::StructType* lower_enum_type(const std::string& name, uint32_t depth = 0) {
        if (auto it = enum_types_.find(name); it != enum_types_.end()) {
            return it->second;
        }
        if (depth > kMaxTypeDepth) {
            set_error("Enum type nesting exceeds kMaxTypeDepth: " + name);
            return nullptr;
        }
        auto decl_it = enum_decls_.find(name);
        if (decl_it == enum_decls_.end()) {
            set_error("Unknown enum type during LLVM lowering: " + name);
            return nullptr;
        }
        const EnumDecl& ed = *decl_it->second;
        std::vector<llvm::Type*> payload_tys;
        for (const auto& v : ed.variants) {
            if (v.payload.has_value()) {
                llvm::Type* pty = lower_type(*v.payload, depth + 1);
                if (pty == nullptr) {
                    return nullptr;
                }
                payload_tys.push_back(pty);
            }
        }
        auto* ety = build_tagged_union_type("enum." + ed.name, payload_tys);
        enum_types_.emplace(ed.name, ety);
        return ety;
    }

    llvm::StructType* lower_result_type(const TelosType& ok_t,
                                        const TelosType& err_t,
                                        uint32_t depth = 0) {
        const std::string key =
            "telos.result." + c_mangle_type(ok_t) + "_" + c_mangle_type(err_t);
        if (auto it = result_types_.find(key); it != result_types_.end()) {
            return it->second;
        }
        if (depth > kMaxTypeDepth) {
            set_error("Result type nesting exceeds kMaxTypeDepth");
            return nullptr;
        }
        llvm::Type* ok_ty = lower_type(ok_t, depth + 1);
        llvm::Type* err_ty = lower_type(err_t, depth + 1);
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

    llvm::StructType* lower_slice_type(const TelosType& elem_t) {
        const std::string key = "telos.slice." + c_mangle_type(elem_t);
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

    llvm::Type* lower_type(const TelosType& t, uint32_t depth = 0) {
        if (depth > kMaxTypeDepth) {
            set_error("Type nesting depth exceeds kMaxTypeDepth in LLVM lowering");
            return nullptr;
        }
        switch (t.kind) {
            case TypeKind::Void:
                return llvm::Type::getVoidTy(ctx_);
            case TypeKind::Bool:
                return llvm::Type::getInt1Ty(ctx_);
            case TypeKind::I32:
                return llvm::Type::getInt32Ty(ctx_);
            case TypeKind::I64:
                return llvm::Type::getInt64Ty(ctx_);
            case TypeKind::U8:
                return llvm::Type::getInt8Ty(ctx_);
            case TypeKind::StrZ:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Handle:
                return llvm::PointerType::getUnqual(ctx_);
            case TypeKind::Own:
                if (!t.elem) {
                    set_error("Own type missing inner elem in LLVM lowering");
                    return nullptr;
                }
                return lower_type(*t.elem, depth + 1);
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
        }
        set_error("Unsupported TelosType in LLVM lowering: " + type_to_string(t));
        return nullptr;
    }

    bool lower_declared_types() {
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

    std::optional<FnAbi> compute_fn_abi(const std::vector<ParamDecl>& params,
                                        const TelosType& ret_type) {
        FnAbi abi;
        const llvm::DataLayout& dl = llvm_mod_->getDataLayout();

        // 1. Return ABI
        llvm::Type* ret_mem_ty = lower_type(ret_type);
        if (ret_mem_ty == nullptr) {
            return std::nullopt;
        }
        abi.ret.telos_type = ret_type;
        abi.ret.mem_ty = ret_mem_ty;
        abi.ret.abi_ty = ret_mem_ty;

        unsigned remaining_gprs = 6;
        if (is_x86_64_sysv_ && is_aggregate_telos_type(ret_type)) {
            const uint64_t sz = dl.getTypeAllocSize(ret_mem_ty);
            const llvm::Align al = dl.getABITypeAlign(ret_mem_ty);
            abi.ret.size = sz;
            abi.ret.align = al;
            const TypeKind unwrapped_k = unwrap_own(ret_type).kind;
            if (sz > 16) {
                abi.ret.kind = AbiKind::SRet;
                abi.ret.abi_ty = llvm::Type::getVoidTy(ctx_);
                if (remaining_gprs > 0) --remaining_gprs;  // hidden sret ptr takes %rdi
            } else if (sz > 8) {
                if (unwrapped_k == TypeKind::Slice) {
                    abi.ret.kind = AbiKind::DirectSlice;
                    abi.ret.abi_ty = ret_mem_ty;  // { ptr, i64 } -> %rax, %rdx
                } else {
                    abi.ret.kind = AbiKind::CoercePair;
                    llvm::Type* lo_ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::Type* hi_ty =
                        llvm::IntegerType::get(ctx_, static_cast<unsigned>((sz - 8) * 8));
                    abi.ret.hi_ty = hi_ty;
                    abi.ret.abi_ty = llvm::StructType::get(ctx_, {lo_ty, hi_ty});
                }
            } else if (sz >= 1) {
                abi.ret.kind = AbiKind::CoerceInt;
                abi.ret.abi_ty = llvm::IntegerType::get(ctx_, static_cast<unsigned>(sz * 8));
            }
        }

        // 2. Parameter ABIs
        abi.params.reserve(params.size());
        for (const auto& p : params) {
            llvm::Type* p_mem_ty = lower_type(p.type);
            if (p_mem_ty == nullptr) {
                return std::nullopt;
            }
            ArgOrRetAbi pabi;
            pabi.telos_type = p.type;
            pabi.mem_ty = p_mem_ty;
            pabi.abi_ty = p_mem_ty;

            if (is_x86_64_sysv_ && is_aggregate_telos_type(p.type)) {
                const uint64_t sz = dl.getTypeAllocSize(p_mem_ty);
                const llvm::Align al = dl.getABITypeAlign(p_mem_ty);
                pabi.size = sz;
                pabi.align = al;
                const TypeKind unwrapped_k = unwrap_own(p.type).kind;
                if (sz > 16) {
                    pabi.kind = AbiKind::ByVal;
                    pabi.abi_ty = llvm::PointerType::getUnqual(ctx_);
                } else if (sz > 8) {
                    if (remaining_gprs >= 2) {
                        remaining_gprs -= 2;
                        if (unwrapped_k == TypeKind::Slice) {
                            pabi.kind = AbiKind::DirectSlice;
                            pabi.abi_ty = p_mem_ty;  // { ptr, i64 } -> 2 GPRs
                        } else {
                            pabi.kind = AbiKind::CoercePair;
                            llvm::Type* lo_ty = llvm::Type::getInt64Ty(ctx_);
                            llvm::Type* hi_ty =
                                llvm::IntegerType::get(ctx_, static_cast<unsigned>((sz - 8) * 8));
                            pabi.hi_ty = hi_ty;
                            pabi.abi_ty = llvm::StructType::get(ctx_, {lo_ty, hi_ty});
                        }
                    } else {
                        // System V ABI: cannot split 16-byte struct across last GPR and stack
                        pabi.kind = AbiKind::ByVal;
                        pabi.abi_ty = llvm::PointerType::getUnqual(ctx_);
                    }
                } else if (sz >= 1) {
                    pabi.kind = AbiKind::CoerceInt;
                    pabi.abi_ty = llvm::IntegerType::get(ctx_, static_cast<unsigned>(sz * 8));
                    if (remaining_gprs > 0) --remaining_gprs;
                }
            } else {
                if (remaining_gprs > 0) --remaining_gprs;
            }

            abi.params.push_back(std::move(pabi));
        }

        return abi;
    }

    llvm::FunctionType* make_llvm_fn_type(const FnAbi& abi) {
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

    void attach_abi_param_ret_attrs(llvm::Function* fn,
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
                    fn->addParamAttr(llvm_arg_idx, llvm::Attribute::ReadOnly);
                    fn->addParamAttr(llvm_arg_idx, llvm::Attribute::NonNull);
                } else if (is_extern && pk == TypeKind::StrZ) {
                    fn->addParamAttr(llvm_arg_idx, llvm::Attribute::ReadOnly);
                    fn->addParamAttr(llvm_arg_idx, llvm::Attribute::NoUndef);
                }
            }
        }
    }

    llvm::MDNode* make_node_md(insight::NodeId nid) {
        if (!emit_node_metadata_) {
            return nullptr;
        }
        auto* c = llvm::ConstantAsMetadata::get(
            llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), static_cast<uint64_t>(nid)));
        return llvm::MDNode::get(ctx_, {c});
    }

    llvm::MDNode* md_for_path(const std::string& json_path, llvm::MDNode* fallback) {
        if (!emit_node_metadata_) {
            return nullptr;
        }
        if (auto it = json_path_to_node_id_.find(json_path); it != json_path_to_node_id_.end()) {
            return make_node_md(it->second);
        }
        return fallback;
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

    llvm::AllocaInst* create_entry_alloca(llvm::Function* fn,
                                          llvm::Type* ty,
                                          const std::string& name) {
        llvm::IRBuilder<> tmp_builder(&fn->getEntryBlock(), fn->getEntryBlock().begin());
        llvm::AllocaInst* ai = tmp_builder.CreateAlloca(ty, nullptr, name);
        return tag(ai);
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

    bool declare_externs() {
        for (const auto& ext : mod_ir_.externs) {
            auto abi_opt = compute_fn_abi(ext.params, ext.ret_type);
            if (!abi_opt.has_value()) {
                return false;
            }
            const FnAbi& abi = *abi_opt;
            auto* fty = make_llvm_fn_type(abi);
            auto* fn = llvm::Function::Create(
                fty, llvm::Function::ExternalLinkage, ext.c_name, llvm_mod_.get());
            fn->addFnAttr(llvm::Attribute::NoUnwind);
            fn->addFnAttr("target-cpu", cpu_);

            attach_abi_param_ret_attrs(fn, abi, /*is_extern=*/true);

            callee_map_[ext.id] = fn;
            callee_abi_.emplace(ext.id, std::move(*abi_opt));
        }
        return true;
    }

    bool declare_functions() {
        llvm_functions_.resize(mod_ir_.functions.size(), nullptr);
        for (size_t i = 0; i < mod_ir_.functions.size(); ++i) {
            const auto& fn_decl = mod_ir_.functions[i];
            auto abi_opt = compute_fn_abi(fn_decl.params, fn_decl.ret_type);
            if (!abi_opt.has_value()) {
                return false;
            }
            const FnAbi& abi = *abi_opt;

            const bool is_external =
                fn_decl.export_c || fn_decl.name == "main" ||
                (force_external_fn_id_.has_value() && fn_decl.id == *force_external_fn_id_);
            const auto linkage = is_external ? llvm::Function::ExternalLinkage
                                             : llvm::Function::InternalLinkage;
            const std::string llvm_sym_name =
                is_external ? fn_decl.name : ("__telos_internal_" + fn_decl.id);

            auto* fty = make_llvm_fn_type(abi);
            auto* fn = llvm::Function::Create(fty, linkage, llvm_sym_name, llvm_mod_.get());
            fn->addFnAttr(llvm::Attribute::NoUnwind);
            fn->addFnAttr("target-cpu", cpu_);

            attach_abi_param_ret_attrs(fn, abi, /*is_extern=*/false);

            // Proof-powered function attributes for verified Pure terminating functions
            // (M1 Hello World `main` has EffectBits::Io, so it remains 100% untouched!)
            const bool fn_reaches_while = reaches_while_fn_ids_.contains(fn_decl.id);
            const bool loops_verified =
                !fn_reaches_while ||
                (verified_.report().vc_checks_failed == 0 &&
                 verified_.report().loops_proved >= total_module_loops_ &&
                 total_module_loops_ > 0);
            const bool is_pure_terminating =
                (fn_decl.effects == EffectBits::Pure) &&
                !calls_extern_fn_ids_.contains(fn_decl.id) &&
                !cyclic_fn_ids_.contains(fn_decl.id) &&
                loops_verified;

            if (is_pure_terminating) {
                fn->addFnAttr(llvm::Attribute::WillReturn);
                if (abi.ret.kind != AbiKind::SRet) {
                    bool touches_arg_mem = false;
                    for (size_t pi = 0; pi < fn_decl.params.size(); ++pi) {
                        if (abi.params[pi].kind == AbiKind::ByVal ||
                            type_contains_pointer(fn_decl.params[pi].type, struct_decls_, enum_decls_)) {
                            touches_arg_mem = true;
                            break;
                        }
                    }
                    if (!touches_arg_mem) {
                        fn->setDoesNotAccessMemory();
                    } else {
                        fn->setOnlyReadsMemory();
                    }
                }
            }

            auto arg_it = fn->arg_begin();
            if (abi.ret.kind == AbiKind::SRet) {
                arg_it->setName("sret.out");
                ++arg_it;
            }
            for (const auto& p : fn_decl.params) {
                arg_it->setName(p.name);
                ++arg_it;
            }

            if (emit_node_metadata_) {
                if (auto it = verified_.symbol_id_to_node_id().find(fn_decl.id);
                    it != verified_.symbol_id_to_node_id().end()) {
                    fn->setMetadata(telos_node_md_kind_, make_node_md(it->second));
                }
            }

            llvm_functions_[i] = fn;
            callee_map_[fn_decl.id] = fn;
            callee_abi_.emplace(fn_decl.id, std::move(*abi_opt));
            fn_id_to_llvm_name_[fn_decl.id] = fn->getName().str();
        }
        return true;
    }

    llvm::GlobalVariable* intern_string_literal(const std::string& val) {
        if (auto it = string_pool_.find(val); it != string_pool_.end()) {
            return it->second;
        }
        auto* arr_const = llvm::ConstantDataArray::getString(ctx_, val, /*AddNull=*/true);
        auto* gv = new llvm::GlobalVariable(
            *llvm_mod_,
            arr_const->getType(),
            /*isConstant=*/true,
            llvm::GlobalValue::PrivateLinkage,
            arr_const,
            ".str");
        gv->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
        gv->setAlignment(llvm::Align(1));
        string_pool_.emplace(val, gv);
        return gv;
    }

    llvm::Value* pack_value_for_abi(llvm::Value* mem_val,
                                    const ArgOrRetAbi& abi,
                                    llvm::Function* cur_fn,
                                    const std::string& label) {
        if (abi.kind == AbiKind::Direct || abi.kind == AbiKind::DirectSlice) {
            return mem_val;
        }
        llvm::AllocaInst* tmp = create_entry_alloca(cur_fn, abi.mem_ty, label + ".abi");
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
            llvm::Value* lo = tag(builder_.CreateAlignedLoad(i64_ty, tmp, safe_align, label + ".lo"));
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

    llvm::Value* unpack_value_from_abi(llvm::Value* abi_val,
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
        tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(abi.mem_ty), tmp));
        const llvm::Align safe_align(std::min<uint64_t>(abi.align.value(), 8));

        if (abi.kind == AbiKind::CoerceInt) {
            tag(builder_.CreateAlignedStore(abi_val, tmp, safe_align));
            return tag(builder_.CreateLoad(abi.mem_ty, tmp, label + ".val"));
        }
        if (abi.kind == AbiKind::CoercePair) {
            llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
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

    bool find_struct_field(const std::string& struct_name,
                           const std::string& field_name,
                           unsigned& field_idx_out,
                           TelosType& field_type_out) {
        auto sit = struct_decls_.find(struct_name);
        if (sit == struct_decls_.end()) {
            set_error("Unknown struct '" + struct_name + "' during LLVM lowering");
            return false;
        }
        const auto& fields = sit->second->fields;
        for (size_t i = 0; i < fields.size(); ++i) {
            if (fields[i].name == field_name) {
                field_idx_out = static_cast<unsigned>(i);
                field_type_out = fields[i].type;
                return true;
            }
        }
        set_error("Struct '" + struct_name + "' has no field '" + field_name + "'");
        return false;
    }

    TypedValue lower_expr(const Expr& expr,
                          llvm::Function* cur_fn,
                          const ScopeStack& scopes,
                          uint32_t depth) {
        if (depth > kMaxIrDepth) {
            set_error("Expression nesting depth exceeds kMaxIrDepth");
            return {};
        }
        return std::visit(
            [&](const auto& node) -> TypedValue {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return {llvm::ConstantInt::getBool(ctx_, node.value), TelosType{TypeKind::Bool}};
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return {llvm::ConstantInt::getSigned(llvm::Type::getInt32Ty(ctx_), node.value),
                            TelosType{TypeKind::I32}};
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return {llvm::ConstantInt::getSigned(llvm::Type::getInt64Ty(ctx_), node.value),
                            TelosType{TypeKind::I64}};
                } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                    return {intern_string_literal(node.value), TelosType{TypeKind::StrZ}};
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    const VarSlot* slot = lookup_var(scopes, node.name);
                    if (slot == nullptr) {
                        set_error("Undeclared variable during LLVM lowering: " + node.name);
                        return {};
                    }
                    return {tag(builder_.CreateLoad(slot->llvm_type, slot->alloca, node.name)),
                            slot->telos_type};
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) {
                        set_error("Null unary operand during LLVM lowering");
                        return {};
                    }
                    TypedValue operand = lower_expr(*node.operand, cur_fn, scopes, depth + 1);
                    if (operand.val == nullptr) {
                        return {};
                    }
                    switch (node.op) {
                        case UnaryOp::Neg:
                            if (cur_fn_overflow_proved_) {
                                return {tag(builder_.CreateNSWNeg(operand.val, "neg")),
                                        std::move(operand.type)};
                            }
                            return {tag(builder_.CreateNeg(operand.val, "neg")),
                                    std::move(operand.type)};
                        case UnaryOp::Not:
                            return {tag(builder_.CreateNot(operand.val, "lnot")),
                                    TelosType{TypeKind::Bool}};
                    }
                    set_error("Unknown UnaryOp during LLVM lowering");
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (!node.lhs || !node.rhs) {
                        set_error("Null binary operand during LLVM lowering");
                        return {};
                    }
                    if (node.op == BinaryOp::And || node.op == BinaryOp::Or) {
                        const bool is_and = (node.op == BinaryOp::And);
                        TypedValue lhs = lower_expr(*node.lhs, cur_fn, scopes, depth + 1);
                        if (lhs.val == nullptr) {
                            return {};
                        }
                        llvm::BasicBlock* lhs_bb = builder_.GetInsertBlock();
                        llvm::BasicBlock* rhs_bb =
                            llvm::BasicBlock::Create(ctx_, is_and ? "land.rhs" : "lor.rhs", cur_fn);
                        llvm::BasicBlock* end_bb =
                            llvm::BasicBlock::Create(ctx_, is_and ? "land.end" : "lor.end", cur_fn);

                        if (is_and) {
                            tag(builder_.CreateCondBr(lhs.val, rhs_bb, end_bb));
                        } else {
                            tag(builder_.CreateCondBr(lhs.val, end_bb, rhs_bb));
                        }

                        builder_.SetInsertPoint(rhs_bb);
                        TypedValue rhs = lower_expr(*node.rhs, cur_fn, scopes, depth + 1);
                        if (rhs.val == nullptr) {
                            return {};
                        }
                        llvm::BasicBlock* rhs_end_bb = builder_.GetInsertBlock();
                        tag(builder_.CreateBr(end_bb));

                        builder_.SetInsertPoint(end_bb);
                        llvm::PHINode* phi =
                            tag(builder_.CreatePHI(llvm::Type::getInt1Ty(ctx_), 2,
                                                   is_and ? "land" : "lor"));
                        phi->addIncoming(llvm::ConstantInt::getBool(ctx_, !is_and), lhs_bb);
                        phi->addIncoming(rhs.val, rhs_end_bb);
                        return {phi, TelosType{TypeKind::Bool}};
                    }

                    TypedValue lhs = lower_expr(*node.lhs, cur_fn, scopes, depth + 1);
                    if (lhs.val == nullptr) {
                        return {};
                    }
                    TypedValue rhs = lower_expr(*node.rhs, cur_fn, scopes, depth + 1);
                    if (rhs.val == nullptr) {
                        return {};
                    }

                    switch (node.op) {
                        case BinaryOp::Add:
                            if (cur_fn_overflow_proved_) {
                                return {tag(builder_.CreateNSWAdd(lhs.val, rhs.val, "add")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateAdd(lhs.val, rhs.val, "add")),
                                    std::move(lhs.type)};
                        case BinaryOp::Sub:
                            if (cur_fn_overflow_proved_) {
                                return {tag(builder_.CreateNSWSub(lhs.val, rhs.val, "sub")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateSub(lhs.val, rhs.val, "sub")),
                                    std::move(lhs.type)};
                        case BinaryOp::Mul:
                            if (cur_fn_overflow_proved_) {
                                return {tag(builder_.CreateNSWMul(lhs.val, rhs.val, "mul")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateMul(lhs.val, rhs.val, "mul")),
                                    std::move(lhs.type)};
                        case BinaryOp::Div:
                            return {tag(builder_.CreateSDiv(lhs.val, rhs.val, "sdiv")),
                                    std::move(lhs.type)};
                        case BinaryOp::Eq:
                            return {tag(builder_.CreateICmpEQ(lhs.val, rhs.val, "eq")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Neq:
                            return {tag(builder_.CreateICmpNE(lhs.val, rhs.val, "ne")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Lt:
                            return {tag(builder_.CreateICmpSLT(lhs.val, rhs.val, "slt")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Lte:
                            return {tag(builder_.CreateICmpSLE(lhs.val, rhs.val, "sle")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Gt:
                            return {tag(builder_.CreateICmpSGT(lhs.val, rhs.val, "sgt")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Gte:
                            return {tag(builder_.CreateICmpSGE(lhs.val, rhs.val, "sge")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::And:
                        case BinaryOp::Or:
                            break;
                    }
                    set_error("Unknown BinaryOp during LLVM lowering");
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    auto it = callee_map_.find(node.callee_id);
                    auto abi_it = callee_abi_.find(node.callee_id);
                    if (it == callee_map_.end() || abi_it == callee_abi_.end()) {
                        set_error("Unknown callee_id during LLVM lowering: " + node.callee_id);
                        return {};
                    }
                    llvm::Function* callee = it->second;
                    const FnAbi& abi = abi_it->second;
                    if (node.args.size() != abi.params.size()) {
                        set_error("Argument count mismatch calling " + node.callee_id);
                        return {};
                    }

                    std::vector<llvm::Value*> call_args;
                    call_args.reserve(node.args.size() + (abi.ret.kind == AbiKind::SRet ? 1 : 0));

                    llvm::AllocaInst* sret_alloca = nullptr;
                    if (abi.ret.kind == AbiKind::SRet) {
                        sret_alloca = create_entry_alloca(cur_fn, abi.ret.mem_ty, "call.sret");
                        call_args.push_back(sret_alloca);
                    }

                    for (size_t k = 0; k < node.args.size(); ++k) {
                        TypedValue av = lower_expr(node.args[k], cur_fn, scopes, depth + 1);
                        if (av.val == nullptr) {
                            return {};
                        }
                        llvm::Value* packed = pack_value_for_abi(
                            av.val, abi.params[k], cur_fn, "arg" + std::to_string(k));
                        call_args.push_back(packed);
                    }

                    llvm::CallInst* ci = nullptr;
                    if (callee->getReturnType()->isVoidTy()) {
                        ci = tag(builder_.CreateCall(callee, call_args));
                    } else {
                        ci = tag(builder_.CreateCall(callee, call_args, "call"));
                    }

                    // Mirror ABI sret/byval attributes onto call site (required by LLVM verifier)
                    unsigned llvm_arg_idx = 0;
                    if (abi.ret.kind == AbiKind::SRet) {
                        ci->addParamAttr(
                            0, llvm::Attribute::getWithStructRetType(ctx_, abi.ret.mem_ty));
                        ci->addParamAttr(0, llvm::Attribute::getWithAlignment(ctx_, abi.ret.align));
                        llvm_arg_idx = 1;
                    }
                    for (size_t k = 0; k < abi.params.size(); ++k, ++llvm_arg_idx) {
                        if (abi.params[k].kind == AbiKind::ByVal) {
                            ci->addParamAttr(
                                llvm_arg_idx,
                                llvm::Attribute::getWithByValType(ctx_, abi.params[k].mem_ty));
                            ci->addParamAttr(
                                llvm_arg_idx,
                                llvm::Attribute::getWithAlignment(ctx_, abi.params[k].align));
                        }
                    }

                    if (abi.ret.kind == AbiKind::SRet) {
                        llvm::Value* loaded = tag(builder_.CreateAlignedLoad(
                            abi.ret.mem_ty, sret_alloca, abi.ret.align, "call.sret.val"));
                        return {loaded, abi.ret.telos_type};
                    }
                    if (abi.ret.telos_type.kind == TypeKind::Void) {
                        return {ci, TelosType{TypeKind::Void}};
                    }
                    llvm::Value* unpacked =
                        unpack_value_from_abi(ci, abi.ret, cur_fn, "call.ret");
                    return {unpacked, abi.ret.telos_type};
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    auto dit = struct_decls_.find(node.type_name);
                    if (dit == struct_decls_.end()) {
                        set_error("Unknown struct in StructInit: " + node.type_name);
                        return {};
                    }
                    llvm::StructType* sty = lower_struct_type(node.type_name);
                    if (sty == nullptr) {
                        return {};
                    }
                    const StructDecl& sd = *dit->second;
                    llvm::AllocaInst* tmp =
                        create_entry_alloca(cur_fn, sty, "struct_init." + node.type_name);
                    tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(sty), tmp));
                    for (size_t i = 0; i < node.field_values.size() && i < sd.fields.size(); ++i) {
                        TypedValue fv =
                            lower_expr(node.field_values[i], cur_fn, scopes, depth + 1);
                        if (fv.val == nullptr) {
                            return {};
                        }
                        llvm::Value* fptr = tag(builder_.CreateStructGEP(
                            sty, tmp, static_cast<unsigned>(i), sd.fields[i].name));
                        tag(builder_.CreateStore(fv.val, fptr));
                    }
                    return {tag(builder_.CreateLoad(sty, tmp, node.type_name)),
                            TelosType::make_struct(node.type_name)};
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) {
                        set_error("Null base in FieldGet during LLVM lowering");
                        return {};
                    }
                    TypedValue bv = lower_expr(*node.base, cur_fn, scopes, depth + 1);
                    if (bv.val == nullptr) {
                        return {};
                    }
                    const bool is_ptr_borrow =
                        (bv.type.kind == TypeKind::Ref || bv.type.kind == TypeKind::MutRef);
                    const TelosType& target_ty =
                        is_ptr_borrow && bv.type.elem ? unwrap_own(*bv.type.elem)
                                                      : unwrap_own(bv.type);
                    if (target_ty.kind != TypeKind::Struct) {
                        set_error("FieldGet on non-struct type: " + type_to_string(bv.type));
                        return {};
                    }
                    unsigned f_idx = 0;
                    TelosType f_type{};
                    if (!find_struct_field(target_ty.name, node.field_name, f_idx, f_type)) {
                        return {};
                    }
                    llvm::StructType* sty = lower_struct_type(target_ty.name);
                    llvm::Type* f_llvm_ty = lower_type(f_type);
                    if (sty == nullptr || f_llvm_ty == nullptr) {
                        return {};
                    }
                    if (is_ptr_borrow) {
                        llvm::Value* fptr = tag(builder_.CreateStructGEP(
                            sty, bv.val, f_idx, "field." + node.field_name + ".ptr"));
                        llvm::Value* fval = tag(builder_.CreateLoad(
                            f_llvm_ty, fptr, "field." + node.field_name));
                        return {fval, std::move(f_type)};
                    }
                    llvm::Value* fval = tag(builder_.CreateExtractValue(
                        bv.val, {f_idx}, "field." + node.field_name));
                    return {fval, std::move(f_type)};
                } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                    auto eit = enum_decls_.find(node.enum_name);
                    if (eit == enum_decls_.end()) {
                        set_error("Unknown enum in EnumInit: " + node.enum_name);
                        return {};
                    }
                    llvm::StructType* ety = lower_enum_type(node.enum_name);
                    if (ety == nullptr) {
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
                        set_error("Unknown variant '" + node.variant_name + "' on enum '" +
                                  node.enum_name + "'");
                        return {};
                    }
                    llvm::AllocaInst* tmp =
                        create_entry_alloca(cur_fn, ety, "enum_init." + node.enum_name);
                    tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(ety), tmp));
                    llvm::Value* tag_ptr = tag(builder_.CreateStructGEP(ety, tmp, 0, "enum.tag"));
                    tag(builder_.CreateStore(
                        llvm::ConstantInt::getSigned(llvm::Type::getInt32Ty(ctx_), v_idx),
                        tag_ptr));
                    if (node.payload != nullptr) {
                        TypedValue pv = lower_expr(*node.payload, cur_fn, scopes, depth + 1);
                        if (pv.val == nullptr) {
                            return {};
                        }
                        llvm::Value* payload_ptr =
                            tag(builder_.CreateStructGEP(ety, tmp, 1, "enum.payload"));
                        tag(builder_.CreateStore(pv.val, payload_ptr));
                    }
                    return {tag(builder_.CreateLoad(ety, tmp, node.enum_name)),
                            TelosType::make_enum(node.enum_name)};
                } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                     std::is_same_v<T, Expr::ErrExpr>) {
                    constexpr bool is_ok = std::is_same_v<T, Expr::OkExpr>;
                    if (!node.value) {
                        set_error(is_ok ? "Null value in OkExpr" : "Null value in ErrExpr");
                        return {};
                    }
                    llvm::StructType* rty = lower_result_type(node.ok_type, node.err_type);
                    if (rty == nullptr) {
                        return {};
                    }
                    TypedValue pv = lower_expr(*node.value, cur_fn, scopes, depth + 1);
                    if (pv.val == nullptr) {
                        return {};
                    }
                    llvm::AllocaInst* tmp =
                        create_entry_alloca(cur_fn, rty, is_ok ? "res.ok" : "res.err");
                    tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), tmp));
                    llvm::Value* tag_ptr = tag(builder_.CreateStructGEP(rty, tmp, 0, "res.tag"));
                    tag(builder_.CreateStore(
                        llvm::ConstantInt::getSigned(llvm::Type::getInt32Ty(ctx_), is_ok ? 0 : 1),
                        tag_ptr));
                    llvm::Value* payload_ptr =
                        tag(builder_.CreateStructGEP(rty, tmp, 1, "res.payload"));
                    tag(builder_.CreateStore(pv.val, payload_ptr));
                    return {tag(builder_.CreateLoad(rty, tmp, is_ok ? "ok" : "err")),
                            TelosType::make_result(node.ok_type, node.err_type)};
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (!node.slice) {
                        set_error("Null slice in SliceLen");
                        return {};
                    }
                    TypedValue sv = lower_expr(*node.slice, cur_fn, scopes, depth + 1);
                    if (sv.val == nullptr) {
                        return {};
                    }
                    llvm::Value* len_val =
                        tag(builder_.CreateExtractValue(sv.val, {1}, "slice.len"));
                    return {len_val, TelosType{TypeKind::I64}};
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (!node.slice || !node.index) {
                        set_error("Null operand in SliceIndex");
                        return {};
                    }
                    TypedValue sv = lower_expr(*node.slice, cur_fn, scopes, depth + 1);
                    if (sv.val == nullptr) {
                        return {};
                    }
                    TypedValue iv = lower_expr(*node.index, cur_fn, scopes, depth + 1);
                    if (iv.val == nullptr) {
                        return {};
                    }
                    const TelosType& slice_ty = unwrap_own(sv.type);
                    if (slice_ty.kind != TypeKind::Slice || !slice_ty.elem) {
                        set_error("SliceIndex on non-slice type: " + type_to_string(sv.type));
                        return {};
                    }
                    llvm::Type* elem_ty = lower_type(*slice_ty.elem);
                    if (elem_ty == nullptr) {
                        return {};
                    }
                    llvm::Value* data_ptr =
                        tag(builder_.CreateExtractValue(sv.val, {0}, "slice.data"));
                    llvm::Value* idx64 = iv.val;
                    if (unwrap_own(iv.type).kind == TypeKind::I32) {
                        idx64 = tag(builder_.CreateSExt(
                            iv.val, llvm::Type::getInt64Ty(ctx_), "idx.sext"));
                    }
                    // Z3 proved 0 <= idx64 < slice_len(s) -> zero runtime bounds check!
                    llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                        elem_ty, data_ptr, idx64, "slice.elem.ptr"));
                    llvm::Value* elem_val =
                        tag(builder_.CreateLoad(elem_ty, elem_ptr, "slice.elem"));
                    return {elem_val, *slice_ty.elem};
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BorrowMut>) {
                    constexpr bool is_mut = std::is_same_v<T, Expr::BorrowMut>;
                    const VarSlot* slot = lookup_var(scopes, node.var_name);
                    if (slot == nullptr) {
                        set_error("Borrow of undeclared variable during LLVM lowering: " +
                                  node.var_name);
                        return {};
                    }
                    TelosType ref_ty = is_mut ? TelosType::make_mut_ref(slot->telos_type)
                                              : TelosType::make_ref(slot->telos_type);
                    return {slot->alloca, std::move(ref_ty)};
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) {
                        set_error("Null operand in Deref during LLVM lowering");
                        return {};
                    }
                    TypedValue ov = lower_expr(*node.operand, cur_fn, scopes, depth + 1);
                    if (ov.val == nullptr) {
                        return {};
                    }
                    if ((ov.type.kind != TypeKind::Ref && ov.type.kind != TypeKind::MutRef) ||
                        !ov.type.elem) {
                        set_error("Deref on non-borrow type: " + type_to_string(ov.type));
                        return {};
                    }
                    llvm::Type* elem_ty = lower_type(*ov.type.elem);
                    if (elem_ty == nullptr) {
                        return {};
                    }
                    return {tag(builder_.CreateLoad(elem_ty, ov.val, "deref")), *ov.type.elem};
                }
            },
            expr.node);
    }

    bool emit_abi_return(llvm::Value* rv, llvm::Function* cur_fn) {
        if (cur_fn_abi_ == nullptr) {
            set_error("Internal error: missing FnAbi during return lowering");
            return false;
        }
        const ArgOrRetAbi& ret_abi = cur_fn_abi_->ret;
        if (ret_abi.kind == AbiKind::SRet) {
            if (cur_sret_arg_ == nullptr) {
                set_error("Internal error: missing sret arg during return lowering");
                return false;
            }
            tag(builder_.CreateAlignedStore(rv, cur_sret_arg_, ret_abi.align));
            tag(builder_.CreateRetVoid());
            return true;
        }
        llvm::Value* packed = pack_value_for_abi(rv, ret_abi, cur_fn, "ret");
        tag(builder_.CreateRet(packed));
        return true;
    }

    bool lower_stmt_list(const std::vector<Stmt>& stmts,
                         const std::string& base_path,
                         llvm::Function* cur_fn,
                         llvm::MDNode* fn_md,
                         ScopeStack& scopes,
                         uint32_t depth) {
        if (depth > kMaxIrDepth) {
            set_error("Statement nesting depth exceeds kMaxIrDepth");
            return false;
        }
        for (size_t idx = 0; idx < stmts.size(); ++idx) {
            if (builder_.GetInsertBlock()->getTerminator() != nullptr) {
                // Skip unreachable trailing statements after Return / full-terminating If / Match.
                break;
            }
            const std::string stmt_path = base_path + "[" + std::to_string(idx) + "]";
            MdScopeGuard md_guard(current_md_, md_for_path(stmt_path, fn_md));

            const Stmt& stmt = stmts[idx];
            const bool ok = std::visit(
                [&](const auto& node) -> bool {
                    using T = std::decay_t<decltype(node)>;
                    if constexpr (std::is_same_v<T, Stmt::Let>) {
                        llvm::Type* var_ty = lower_type(node.type);
                        if (var_ty == nullptr) {
                            return false;
                        }
                        // Evaluate initializer BEFORE binding `node.name` into current scope.
                        llvm::Value* init_val = nullptr;
                        if (node.init.has_value()) {
                            TypedValue iv = lower_expr(*node.init, cur_fn, scopes, depth + 1);
                            if (iv.val == nullptr) {
                                return false;
                            }
                            init_val = iv.val;
                        }
                        llvm::AllocaInst* alloca = create_entry_alloca(cur_fn, var_ty, node.name);
                        if (init_val != nullptr) {
                            tag(builder_.CreateStore(init_val, alloca));
                        }
                        scopes.back()[node.name] = VarSlot{alloca, var_ty, node.type};
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        TypedValue val = lower_expr(node.value, cur_fn, scopes, depth + 1);
                        if (val.val == nullptr) {
                            return false;
                        }
                        const VarSlot* slot = lookup_var(scopes, node.name);
                        if (slot == nullptr) {
                            set_error("Assignment to undeclared variable during LLVM lowering: " +
                                      node.name);
                            return false;
                        }
                        tag(builder_.CreateStore(val.val, slot->alloca));
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                        TypedValue vv = lower_expr(node.value, cur_fn, scopes, depth + 1);
                        if (vv.val == nullptr) {
                            return false;
                        }
                        const VarSlot* slot = lookup_var(scopes, node.var_name);
                        if (slot == nullptr) {
                            set_error("FieldSet on undeclared variable during LLVM lowering: " +
                                      node.var_name);
                            return false;
                        }
                        llvm::Value* base_ptr = nullptr;
                        const TelosType* struct_ty = nullptr;
                        if (slot->telos_type.kind == TypeKind::MutRef && slot->telos_type.elem) {
                            base_ptr = tag(builder_.CreateLoad(
                                llvm::PointerType::getUnqual(ctx_),
                                slot->alloca,
                                node.var_name + ".ptr"));
                            struct_ty = &unwrap_own(*slot->telos_type.elem);
                        } else {
                            base_ptr = slot->alloca;
                            struct_ty = &unwrap_own(slot->telos_type);
                        }
                        if (struct_ty->kind != TypeKind::Struct) {
                            set_error("FieldSet on non-struct variable '" + node.var_name + "'");
                            return false;
                        }
                        unsigned f_idx = 0;
                        TelosType f_type{};
                        if (!find_struct_field(struct_ty->name, node.field_name, f_idx, f_type)) {
                            return false;
                        }
                        llvm::StructType* sty = lower_struct_type(struct_ty->name);
                        if (sty == nullptr) {
                            return false;
                        }
                        llvm::Value* fptr = tag(builder_.CreateStructGEP(
                            sty, base_ptr, f_idx, node.field_name + ".ptr"));
                        tag(builder_.CreateStore(vv.val, fptr));
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                        TypedValue vv = lower_expr(node.value, cur_fn, scopes, depth + 1);
                        if (vv.val == nullptr) {
                            return false;
                        }
                        const VarSlot* slot = lookup_var(scopes, node.var_name);
                        if (slot == nullptr) {
                            set_error("DerefAssign on undeclared variable during LLVM lowering: " +
                                      node.var_name);
                            return false;
                        }
                        llvm::Value* target_ptr = tag(builder_.CreateLoad(
                            llvm::PointerType::getUnqual(ctx_),
                            slot->alloca,
                            node.var_name + ".ptr"));
                        tag(builder_.CreateStore(vv.val, target_ptr));
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        TypedValue cond = lower_expr(node.cond, cur_fn, scopes, depth + 1);
                        if (cond.val == nullptr) {
                            return false;
                        }
                        llvm::BasicBlock* then_bb =
                            llvm::BasicBlock::Create(ctx_, "if.then", cur_fn);
                        llvm::BasicBlock* else_bb =
                            llvm::BasicBlock::Create(ctx_, "if.else", cur_fn);
                        llvm::BasicBlock* merge_bb = llvm::BasicBlock::Create(ctx_, "if.end");

                        tag(builder_.CreateCondBr(cond.val, then_bb, else_bb));

                        builder_.SetInsertPoint(then_bb);
                        scopes.emplace_back();
                        if (!lower_stmt_list(node.then_body,
                                             stmt_path + ".then_body",
                                             cur_fn,
                                             fn_md,
                                             scopes,
                                             depth + 1)) {
                            scopes.pop_back();
                            delete merge_bb;
                            return false;
                        }
                        scopes.pop_back();
                        const bool then_falls =
                            (builder_.GetInsertBlock()->getTerminator() == nullptr);
                        if (then_falls) {
                            tag(builder_.CreateBr(merge_bb));
                        }

                        builder_.SetInsertPoint(else_bb);
                        scopes.emplace_back();
                        if (!lower_stmt_list(node.else_body,
                                             stmt_path + ".else_body",
                                             cur_fn,
                                             fn_md,
                                             scopes,
                                             depth + 1)) {
                            scopes.pop_back();
                            if (!merge_bb->use_empty()) {
                                merge_bb->insertInto(cur_fn);
                            } else {
                                delete merge_bb;
                            }
                            return false;
                        }
                        scopes.pop_back();
                        const bool else_falls =
                            (builder_.GetInsertBlock()->getTerminator() == nullptr);
                        if (else_falls) {
                            tag(builder_.CreateBr(merge_bb));
                        }

                        if (then_falls || else_falls) {
                            merge_bb->insertInto(cur_fn);
                            builder_.SetInsertPoint(merge_bb);
                        } else {
                            delete merge_bb;
                        }
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::While>) {
                        llvm::BasicBlock* cond_bb =
                            llvm::BasicBlock::Create(ctx_, "while.cond", cur_fn);
                        llvm::BasicBlock* body_bb =
                            llvm::BasicBlock::Create(ctx_, "while.body", cur_fn);
                        llvm::BasicBlock* end_bb =
                            llvm::BasicBlock::Create(ctx_, "while.end", cur_fn);

                        tag(builder_.CreateBr(cond_bb));

                        builder_.SetInsertPoint(cond_bb);
                        {
                            MdScopeGuard cond_md_guard(
                                current_md_, md_for_path(stmt_path + ".cond", current_md_));
                            TypedValue cond = lower_expr(node.cond, cur_fn, scopes, depth + 1);
                            if (cond.val == nullptr) {
                                return false;
                            }
                            tag(builder_.CreateCondBr(cond.val, body_bb, end_bb));
                        }

                        builder_.SetInsertPoint(body_bb);
                        scopes.emplace_back();
                        if (!lower_stmt_list(node.body,
                                             stmt_path + ".body",
                                             cur_fn,
                                             fn_md,
                                             scopes,
                                             depth + 1)) {
                            scopes.pop_back();
                            return false;
                        }
                        scopes.pop_back();
                        if (builder_.GetInsertBlock()->getTerminator() == nullptr) {
                            tag(builder_.CreateBr(cond_bb));
                        }

                        builder_.SetInsertPoint(end_bb);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                        if (node.arms.empty()) {
                            set_error("Empty Match statement during LLVM lowering");
                            return false;
                        }
                        TypedValue sv = lower_expr(node.scrutinee, cur_fn, scopes, depth + 1);
                        if (sv.val == nullptr) {
                            return false;
                        }
                        const TelosType& sc_ty = unwrap_own(sv.type);
                        llvm::Type* sc_llvm_ty = sv.val->getType();

                        llvm::AllocaInst* sc_alloca =
                            create_entry_alloca(cur_fn, sc_llvm_ty, "match.scrutinee");
                        tag(builder_.CreateStore(sv.val, sc_alloca));
                        llvm::Value* tag_ptr =
                            tag(builder_.CreateStructGEP(sc_llvm_ty, sc_alloca, 0, "match.tag.ptr"));
                        llvm::Value* tag_val = tag(builder_.CreateLoad(
                            llvm::Type::getInt32Ty(ctx_), tag_ptr, "match.tag"));

                        struct ArmInfo {
                            int32_t disc = 0;
                            std::optional<TelosType> payload_type;
                            llvm::BasicBlock* bb = nullptr;
                        };
                        std::vector<ArmInfo> arm_infos;
                        arm_infos.reserve(node.arms.size());

                        for (size_t k = 0; k < node.arms.size(); ++k) {
                            const auto& arm = node.arms[k];
                            ArmInfo info;
                            if (sc_ty.kind == TypeKind::Result) {
                                if (arm.variant_name == "Ok") {
                                    info.disc = 0;
                                    if (sc_ty.elem) info.payload_type = *sc_ty.elem;
                                } else if (arm.variant_name == "Err") {
                                    info.disc = 1;
                                    if (sc_ty.err_type) info.payload_type = *sc_ty.err_type;
                                } else {
                                    set_error("Unknown Result match arm: " + arm.variant_name);
                                    return false;
                                }
                            } else if (sc_ty.kind == TypeKind::Enum) {
                                auto eit = enum_decls_.find(sc_ty.name);
                                if (eit == enum_decls_.end()) {
                                    set_error("Unknown enum in Match: " + sc_ty.name);
                                    return false;
                                }
                                bool found = false;
                                for (size_t vi = 0; vi < eit->second->variants.size(); ++vi) {
                                    if (eit->second->variants[vi].name == arm.variant_name) {
                                        info.disc = static_cast<int32_t>(vi);
                                        info.payload_type = eit->second->variants[vi].payload;
                                        found = true;
                                        break;
                                    }
                                }
                                if (!found) {
                                    set_error("Unknown enum variant in Match: " + arm.variant_name);
                                    return false;
                                }
                            } else {
                                set_error("Match scrutinee is not Enum or Result");
                                return false;
                            }
                            info.bb = llvm::BasicBlock::Create(
                                ctx_, "match.arm." + arm.variant_name, cur_fn);
                            arm_infos.push_back(std::move(info));
                        }

                        llvm::BasicBlock* merge_bb = llvm::BasicBlock::Create(ctx_, "match.end");
                        // Exhaustive match: use the last arm as default (no unreachable trap!)
                        llvm::SwitchInst* sw = tag(builder_.CreateSwitch(
                            tag_val,
                            arm_infos.back().bb,
                            static_cast<unsigned>(arm_infos.size() - 1)));
                        for (size_t k = 0; k + 1 < arm_infos.size(); ++k) {
                            sw->addCase(
                                llvm::ConstantInt::getSigned(
                                    llvm::Type::getInt32Ty(ctx_), arm_infos[k].disc),
                                arm_infos[k].bb);
                        }

                        bool any_falls_through = false;
                        for (size_t k = 0; k < node.arms.size(); ++k) {
                            const auto& arm = node.arms[k];
                            const auto& info = arm_infos[k];
                            builder_.SetInsertPoint(info.bb);
                            scopes.emplace_back();
                            if (arm.bind_name.has_value() && info.payload_type.has_value()) {
                                llvm::Type* p_llvm_ty = lower_type(*info.payload_type);
                                if (p_llvm_ty == nullptr) {
                                    scopes.pop_back();
                                    if (!merge_bb->use_empty()) {
                                        merge_bb->insertInto(cur_fn);
                                    } else {
                                        delete merge_bb;
                                    }
                                    return false;
                                }
                                llvm::Value* payload_ptr = tag(builder_.CreateStructGEP(
                                    sc_llvm_ty, sc_alloca, 1, "match.payload.ptr"));
                                llvm::Value* payload_val = tag(builder_.CreateLoad(
                                    p_llvm_ty, payload_ptr, *arm.bind_name + ".val"));
                                llvm::AllocaInst* bind_alloca =
                                    create_entry_alloca(cur_fn, p_llvm_ty, *arm.bind_name);
                                tag(builder_.CreateStore(payload_val, bind_alloca));
                                scopes.back()[*arm.bind_name] =
                                    VarSlot{bind_alloca, p_llvm_ty, *info.payload_type};
                            }

                            if (!lower_stmt_list(arm.body,
                                                 stmt_path + ".arms[" + std::to_string(k) + "].body",
                                                 cur_fn,
                                                 fn_md,
                                                 scopes,
                                                 depth + 1)) {
                                scopes.pop_back();
                                if (!merge_bb->use_empty()) {
                                    merge_bb->insertInto(cur_fn);
                                } else {
                                    delete merge_bb;
                                }
                                return false;
                            }
                            scopes.pop_back();
                            if (builder_.GetInsertBlock()->getTerminator() == nullptr) {
                                any_falls_through = true;
                                tag(builder_.CreateBr(merge_bb));
                            }
                        }

                        if (any_falls_through) {
                            merge_bb->insertInto(cur_fn);
                            builder_.SetInsertPoint(merge_bb);
                        } else {
                            delete merge_bb;
                        }
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        if (node.value.has_value()) {
                            TypedValue rv = lower_expr(*node.value, cur_fn, scopes, depth + 1);
                            if (rv.val == nullptr) {
                                return false;
                            }
                            return emit_abi_return(rv.val, cur_fn);
                        }
                        tag(builder_.CreateRetVoid());
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        TypedValue v = lower_expr(node.expr, cur_fn, scopes, depth + 1);
                        return v.val != nullptr;
                    }
                    return false;
                },
                stmt.node);
            if (!ok) {
                return false;
            }
        }
        return true;
    }

    bool lower_function_bodies() {
        for (size_t i = 0; i < mod_ir_.functions.size(); ++i) {
            const auto& fn_decl = mod_ir_.functions[i];
            llvm::Function* fn = llvm_functions_[i];
            const FnAbi& abi = callee_abi_.at(fn_decl.id);
            const std::string fn_path = "$.functions[" + std::to_string(i) + "]";

            cur_fn_id_ = fn_decl.id;
            cur_fn_abi_ = &abi;
            cur_fn_overflow_proved_ = overflow_proved_fn_ids_.contains(fn_decl.id);
            cur_sret_arg_ = nullptr;

            llvm::MDNode* fn_md = nullptr;
            if (emit_node_metadata_) {
                if (auto it = verified_.symbol_id_to_node_id().find(fn_decl.id);
                    it != verified_.symbol_id_to_node_id().end()) {
                    fn_md = make_node_md(it->second);
                } else {
                    fn_md = md_for_path(fn_path, nullptr);
                }
            }
            MdScopeGuard fn_md_guard(current_md_, fn_md);

            llvm::BasicBlock* entry = llvm::BasicBlock::Create(ctx_, "entry", fn);
            builder_.SetInsertPoint(entry);

            ScopeStack scopes;
            scopes.emplace_back();

            auto arg_it = fn->arg_begin();
            if (abi.ret.kind == AbiKind::SRet) {
                cur_sret_arg_ = &(*arg_it);
                ++arg_it;
            }

            for (size_t p_idx = 0; p_idx < fn_decl.params.size(); ++p_idx, ++arg_it) {
                const auto& p = fn_decl.params[p_idx];
                const auto& pabi = abi.params[p_idx];
                const std::string p_path = fn_path + ".params[" + std::to_string(p_idx) + "]";
                MdScopeGuard param_md_guard(current_md_, md_for_path(p_path, fn_md));

                llvm::AllocaInst* alloca = create_entry_alloca(fn, pabi.mem_ty, p.name);
                if (pabi.kind == AbiKind::Direct || pabi.kind == AbiKind::DirectSlice) {
                    tag(builder_.CreateStore(&(*arg_it), alloca));
                } else {
                    llvm::Value* unpacked =
                        unpack_value_from_abi(&(*arg_it), pabi, fn, p.name + ".arg");
                    tag(builder_.CreateStore(unpacked, alloca));
                }
                scopes.back()[p.name] = VarSlot{alloca, pabi.mem_ty, p.type};
            }

            if (!lower_stmt_list(fn_decl.body, fn_path + ".body", fn, fn_md, scopes, 1)) {
                return false;
            }

            if (builder_.GetInsertBlock()->getTerminator() == nullptr) {
                if (fn_decl.ret_type.kind == TypeKind::Void) {
                    tag(builder_.CreateRetVoid());
                } else {
                    set_error("Non-void function '" + fn_decl.name +
                              "' reached end of body without terminator");
                    return false;
                }
            }
        }
        cur_fn_abi_ = nullptr;
        cur_sret_arg_ = nullptr;
        cur_fn_overflow_proved_ = false;
        return true;
    }

    llvm::Value* lower_test_literal(const Expr& expr, TelosType expected_type) {
        const auto cv = eval_test_literal_concrete(expr, expected_type);
        if (!cv.has_value()) {
            set_error("Unsupported or mismatched literal in JIT test thunk for expected type '" +
                      std::string(type_to_string(expected_type)) + "'");
            return nullptr;
        }
        switch (cv->kind) {
            case TypeKind::Bool:
                return llvm::ConstantInt::getBool(ctx_, cv->bool_val);
            case TypeKind::I32:
                return llvm::ConstantInt::get(
                    llvm::Type::getInt32Ty(ctx_),
                    static_cast<uint64_t>(static_cast<uint32_t>(cv->i32_val)),
                    /*isSigned=*/false);
            case TypeKind::I64:
                return llvm::ConstantInt::get(
                    llvm::Type::getInt64Ty(ctx_),
                    static_cast<uint64_t>(cv->i64_val),
                    /*isSigned=*/false);
            case TypeKind::U8:
                return llvm::ConstantInt::get(
                    llvm::Type::getInt8Ty(ctx_),
                    static_cast<uint64_t>(cv->u8_val),
                    /*isSigned=*/false);
            case TypeKind::StrZ:
                return intern_string_literal(cv->str_val);
            default:
                set_error("Unsupported parameter type in JIT test thunk: " +
                          std::string(type_to_string(expected_type)));
                return nullptr;
        }
    }

    bool emit_test_thunks() {
        if (thunks_.empty()) {
            return true;
        }

        std::unordered_map<std::string, const FuncDecl*> fn_by_id;
        fn_by_id.reserve(mod_ir_.functions.size());
        for (const auto& fn : mod_ir_.functions) {
            fn_by_id.emplace(fn.id, &fn);
        }

        for (const auto& thunk : thunks_) {
            const auto decl_it = fn_by_id.find(thunk.target_fn_id);
            const auto llvm_it = callee_map_.find(thunk.target_fn_id);
            if (decl_it == fn_by_id.end() || llvm_it == callee_map_.end()) {
                set_error("Unknown target function '" + thunk.target_fn_id +
                          "' for JIT test thunk '" + thunk.thunk_name + "'");
                return false;
            }
            const FuncDecl& target_decl = *decl_it->second;
            llvm::Function* target_fn = llvm_it->second;
            if (thunk.args.size() != target_decl.params.size()) {
                set_error("Argument count mismatch in JIT test thunk '" + thunk.thunk_name + "'");
                return false;
            }

            llvm::Type* thunk_ret_ty = nullptr;
            switch (target_decl.ret_type.kind) {
                case TypeKind::Void:
                case TypeKind::Bool:
                case TypeKind::I32:
                case TypeKind::I64:
                case TypeKind::U8:
                    thunk_ret_ty = llvm::Type::getInt64Ty(ctx_);
                    break;
                case TypeKind::StrZ:
                    thunk_ret_ty = llvm::PointerType::getUnqual(ctx_);
                    break;
                default:
                    set_error("Unsupported return type '" +
                              std::string(type_to_string(target_decl.ret_type)) +
                              "' in JIT test thunk for '" + target_decl.id + "'");
                    return false;
            }

            if (llvm_mod_->getNamedValue(thunk.thunk_name) != nullptr) {
                set_error("JIT test thunk symbol '" + thunk.thunk_name +
                          "' collides with an existing module symbol");
                return false;
            }
            auto* thunk_fty = llvm::FunctionType::get(thunk_ret_ty, {}, /*isVarArg=*/false);
            auto* thunk_fn = llvm::Function::Create(
                thunk_fty, llvm::Function::ExternalLinkage, thunk.thunk_name, llvm_mod_.get());
            thunk_fn->addFnAttr(llvm::Attribute::NoUnwind);
            thunk_fn->addFnAttr("target-cpu", cpu_);

            llvm::BasicBlock* entry = llvm::BasicBlock::Create(ctx_, "entry", thunk_fn);
            builder_.SetInsertPoint(entry);
            MdScopeGuard thunk_md_guard(current_md_, nullptr);

            std::vector<llvm::Value*> arg_vals;
            arg_vals.reserve(thunk.args.size());
            for (size_t j = 0; j < thunk.args.size(); ++j) {
                llvm::Value* v = lower_test_literal(thunk.args[j], target_decl.params[j].type);
                if (v == nullptr) {
                    return false;
                }
                arg_vals.push_back(v);
            }

            if (target_decl.ret_type.kind == TypeKind::Void) {
                builder_.CreateCall(target_fn, arg_vals);
                builder_.CreateRet(llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0));
            } else {
                llvm::CallInst* call_val = builder_.CreateCall(target_fn, arg_vals, "res");
                switch (target_decl.ret_type.kind) {
                    case TypeKind::Bool:
                    case TypeKind::U8:
                        builder_.CreateRet(builder_.CreateZExt(
                            call_val, llvm::Type::getInt64Ty(ctx_), "res.zext"));
                        break;
                    case TypeKind::I32:
                        builder_.CreateRet(builder_.CreateSExt(
                            call_val, llvm::Type::getInt64Ty(ctx_), "res.sext"));
                        break;
                    case TypeKind::I64:
                    case TypeKind::StrZ:
                        builder_.CreateRet(call_val);
                        break;
                    default:
                        return false;
                }
            }
        }
        return true;
    }

    const VerifiedTelosModule& verified_;
    const TelosModule& mod_ir_;
    llvm::LLVMContext& ctx_;
    llvm::IRBuilder<> builder_;
    std::string cpu_;
    bool emit_node_metadata_ = true;
    std::optional<std::string_view> force_external_fn_id_;
    std::span<const ThunkSpec> thunks_;
    bool is_x86_64_sysv_ = false;

    std::unordered_map<std::string, const StructDecl*> struct_decls_;
    std::unordered_map<std::string, const EnumDecl*> enum_decls_;
    std::unordered_map<std::string, llvm::StructType*> struct_types_;
    std::unordered_map<std::string, llvm::StructType*> enum_types_;
    std::unordered_map<std::string, llvm::StructType*> result_types_;
    std::unordered_map<std::string, llvm::StructType*> slice_types_;

    std::unordered_set<std::string> overflow_proved_fn_ids_;
    std::unordered_set<std::string> cyclic_fn_ids_;
    std::unordered_set<std::string> calls_extern_fn_ids_;
    std::unordered_set<std::string> reaches_while_fn_ids_;
    size_t total_module_loops_ = 0;

    std::string cur_fn_id_;
    const FnAbi* cur_fn_abi_ = nullptr;
    llvm::Argument* cur_sret_arg_ = nullptr;
    bool cur_fn_overflow_proved_ = false;

    unsigned telos_node_md_kind_ = 0;
    llvm::MDNode* current_md_ = nullptr;
    std::unordered_map<std::string, insight::NodeId> json_path_to_node_id_;

    std::unique_ptr<llvm::Module> llvm_mod_;
    std::vector<llvm::Function*> llvm_functions_;
    std::unordered_map<std::string, llvm::Function*> callee_map_;
    std::unordered_map<std::string, FnAbi> callee_abi_;
    std::unordered_map<std::string, std::string> fn_id_to_llvm_name_;
    std::map<std::string, llvm::GlobalVariable*> string_pool_;
    std::string error_;
};

bool run_optimization_pipeline(llvm::Module& mod,
                               llvm::TargetMachine& tm,
                               OptLevel opt_level,
                               std::string& error_out) {
    if (opt_level == OptLevel::O2 || opt_level == OptLevel::O3) {
        llvm::LoopAnalysisManager LAM;
        llvm::FunctionAnalysisManager FAM;
        llvm::CGSCCAnalysisManager CGAM;
        llvm::ModuleAnalysisManager MAM;

        llvm::PassBuilder PB(&tm);
        PB.registerModuleAnalyses(MAM);
        PB.registerCGSCCAnalyses(CGAM);
        PB.registerFunctionAnalyses(FAM);
        PB.registerLoopAnalyses(LAM);
        PB.crossRegisterProxies(LAM, FAM, CGAM, MAM);

        const llvm::OptimizationLevel llvm_opt =
            (opt_level == OptLevel::O3) ? llvm::OptimizationLevel::O3
                                        : llvm::OptimizationLevel::O2;
        llvm::ModulePassManager MPM = PB.buildPerModuleDefaultPipeline(llvm_opt);
        MPM.run(mod, MAM);
    }

    std::string verify_err;
    llvm::raw_string_ostream verify_os(verify_err);
    if (llvm::verifyModule(mod, &verify_os)) {
        verify_os.flush();
        error_out = "LLVM module verification failed after optimization: " + verify_err;
        return false;
    }
    return true;
}

class CHeaderEmitter {
public:
    explicit CHeaderEmitter(const TelosModule& mod) : mod_(mod) {
        for (const auto& sd : mod_.structs) {
            struct_map_.emplace(sd.name, &sd);
        }
        for (const auto& ed : mod_.enums) {
            enum_map_.emplace(ed.name, &ed);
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
            oss << c_type_name(fn.ret_type) << ' ' << fn.name << '(';
            if (fn.params.empty()) {
                oss << "void";
            } else {
                for (size_t i = 0; i < fn.params.size(); ++i) {
                    if (i > 0) {
                        oss << ", ";
                    }
                    oss << c_type_name(fn.params[i].type) << ' ' << fn.params[i].name;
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
    std::string c_const_ptr_to(const TelosType& elem) const {
        const TelosType& inner = unwrap_own(elem);
        if (inner.kind == TypeKind::StrZ) {
            return "const char* const*";
        }
        return "const " + c_type_name(inner) + "*";
    }

    std::string c_type_name(const TelosType& t) const {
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
            case TypeKind::StrZ:
                return "const char*";
            case TypeKind::Struct:
            case TypeKind::Enum:
            case TypeKind::Handle:
                return t.name;
            case TypeKind::Own:
                return t.elem ? c_type_name(*t.elem) : std::string("void");
            case TypeKind::Ref:
                return t.elem ? c_const_ptr_to(*t.elem) : std::string("const void*");
            case TypeKind::MutRef:
                return t.elem ? (c_type_name(unwrap_own(*t.elem)) + "*") : std::string("void*");
            case TypeKind::Slice:
                return "telos_slice_" + (t.elem ? c_mangle_type(*t.elem) : std::string("void"));
            case TypeKind::Result:
                return "telos_result_" +
                       (t.elem ? c_mangle_type(*t.elem) : std::string("void")) + "_" +
                       (t.err_type ? c_mangle_type(*t.err_type) : std::string("void"));
        }
        return "void";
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
            case TypeKind::StrZ:
            case TypeKind::Handle:
                return false;
            case TypeKind::Own:
            case TypeKind::Ref:
            case TypeKind::MutRef:
            case TypeKind::Slice:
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
            case TypeKind::StrZ:
                break;
            case TypeKind::Handle:
                if (emitted_.insert("handle:" + t.name).second) {
                    defs_ << "typedef void* " << t.name << ";\n";
                }
                break;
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
            case TypeKind::Slice:
                if (t.elem) {
                    const std::string sname = c_type_name(t);
                    if (emitted_.contains("slice:" + sname)) {
                        break;
                    }
                    // A slice holds only `const Elem* data;`, so if Elem is currently in progress
                    // or transitively reaches an in-progress type (direct or mutual recursion
                    // through slices), emit a C11 forward declaration `typedef struct T T;` to
                    // break the cycle cleanly without incomplete-type errors or stack overflow.
                    const TelosType& unwrapped = unwrap_own(*t.elem);
                    std::unordered_set<std::string> seen;
                    const bool cyclic = reaches_in_progress(unwrapped, seen);
                    if (cyclic && unwrapped.kind == TypeKind::Struct &&
                        !emitted_.contains("struct:" + unwrapped.name)) {
                        if (forward_declared_structs_.insert(unwrapped.name).second) {
                            defs_ << "typedef struct " << unwrapped.name << " " << unwrapped.name
                                  << ";\n";
                        }
                    } else if (cyclic && unwrapped.kind == TypeKind::Enum &&
                               !emitted_.contains("enum:" + unwrapped.name)) {
                        if (forward_declared_enums_.insert(unwrapped.name).second) {
                            defs_ << "typedef struct " << unwrapped.name << " " << unwrapped.name
                                  << ";\n";
                        }
                    } else if (cyclic && unwrapped.kind == TypeKind::Result) {
                        const std::string rname = c_type_name(unwrapped);
                        if (!emitted_.contains("result:" + rname)) {
                            if (forward_declared_results_.insert(rname).second) {
                                defs_ << "typedef struct " << rname << " " << rname << ";\n";
                                deferred_types_.push_back(unwrapped);
                            }
                        }
                    } else if (cyclic && unwrapped.kind == TypeKind::Slice) {
                        const std::string inner_sname = c_type_name(unwrapped);
                        if (!emitted_.contains("slice:" + inner_sname)) {
                            if (forward_declared_slices_.insert(inner_sname).second) {
                                defs_ << "typedef struct " << inner_sname << " " << inner_sname
                                      << ";\n";
                                deferred_types_.push_back(unwrapped);
                            }
                        }
                    } else {
                        emit_type_deps(*t.elem, depth + 1);
                    }
                    if (emitted_.insert("slice:" + sname).second) {
                        if (forward_declared_slices_.contains(sname)) {
                            defs_ << "struct " << sname << " { " << c_const_ptr_to(*t.elem)
                                  << " data; int64_t len; };\n";
                        } else {
                            defs_ << "typedef struct { " << c_const_ptr_to(*t.elem)
                                  << " data; int64_t len; } " << sname << ";\n";
                        }
                    }
                }
                break;
            case TypeKind::Result:
                if (t.elem && t.err_type) {
                    const std::string rname = c_type_name(t);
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
                            defs_ << "typedef struct {\n";
                        }
                        defs_ << "    int32_t tag;\n"
                              << "    union {\n"
                              << "        " << c_type_name(*t.elem) << " ok;\n"
                              << "        " << c_type_name(*t.err_type) << " err;\n"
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
            defs_ << "typedef struct {";
        }
        if (sd.fields.empty()) {
            defs_ << " uint8_t _telos_empty;";
        } else {
            for (const auto& f : sd.fields) {
                defs_ << " " << c_type_name(f.type) << " " << f.name << ";";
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
                defs_ << "typedef struct {\n";
            }
            defs_ << "    int32_t tag;\n"
                  << "    union {\n";
            for (const auto& v : ed.variants) {
                if (v.payload.has_value()) {
                    defs_ << "        " << c_type_name(*v.payload) << " " << v.name << ";\n";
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
                defs_ << "typedef struct {\n"
                      << "    int32_t tag;\n"
                      << "} " << ed.name << ";\n";
            }
        }
    }

    const TelosModule& mod_;
    std::unordered_map<std::string, const StructDecl*> struct_map_;
    std::unordered_map<std::string, const EnumDecl*> enum_map_;
    std::unordered_set<std::string> emitted_;
    std::unordered_set<std::string> in_progress_structs_;
    std::unordered_set<std::string> forward_declared_structs_;
    std::unordered_set<std::string> in_progress_enums_;
    std::unordered_set<std::string> forward_declared_enums_;
    std::unordered_set<std::string> forward_declared_results_;
    std::unordered_set<std::string> forward_declared_slices_;
    std::vector<TelosType> deferred_types_;
    std::ostringstream defs_;
};

}  // namespace

CodegenResult TelosLlvmBackend::emit_ir(const VerifiedTelosModule& verified,
                                        const CodegenOptions& opts) {
    TargetSetup ts = create_target_machine(opts);
    if (!ts.ok) {
        return CodegenResult{false, {}, std::move(ts.error)};
    }

    llvm::LLVMContext ctx;
    ModuleLowerer lowerer(
        verified, ctx, ts.triple, ts.cpu, ts.tm->createDataLayout(), opts.emit_node_metadata);
    auto lowered = lowerer.run();
    if (!lowered.ok) {
        return CodegenResult{false, {}, std::move(lowered.error)};
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
        return CodegenResult{false, {}, std::move(opt_err)};
    }

    std::string ir_str;
    llvm::raw_string_ostream ir_os(ir_str);
    lowered.module->print(ir_os, nullptr);
    ir_os.flush();
    return CodegenResult{true, std::move(ir_str), {}};
}

CodegenResult TelosLlvmBackend::emit_object(const VerifiedTelosModule& verified,
                                            const std::string& obj_path,
                                            const CodegenOptions& opts) {
    if (obj_path.empty()) {
        return CodegenResult{false, {}, "Object output path must not be empty"};
    }

    TargetSetup ts = create_target_machine(opts);
    if (!ts.ok) {
        return CodegenResult{false, {}, std::move(ts.error)};
    }

    llvm::LLVMContext ctx;
    ModuleLowerer lowerer(
        verified, ctx, ts.triple, ts.cpu, ts.tm->createDataLayout(), opts.emit_node_metadata);
    auto lowered = lowerer.run();
    if (!lowered.ok) {
        return CodegenResult{false, {}, std::move(lowered.error)};
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
        return CodegenResult{false, {}, std::move(opt_err)};
    }

    std::string ir_str;
    llvm::raw_string_ostream ir_os(ir_str);
    lowered.module->print(ir_os, nullptr);
    ir_os.flush();

    std::error_code ec;
    llvm::raw_fd_ostream dest(obj_path, ec, llvm::sys::fs::OF_None);
    if (ec) {
        return CodegenResult{
            false, {}, "Failed to open object file '" + obj_path + "': " + ec.message()};
    }

    llvm::legacy::PassManager emit_pm;
    if (ts.tm->addPassesToEmitFile(emit_pm, dest, nullptr, llvm::CodeGenFileType::ObjectFile)) {
        return CodegenResult{
            false,
            {},
            "TargetMachine cannot emit an object file for target '" + ts.triple + "'"};
    }

    emit_pm.run(*lowered.module);
    dest.flush();
    if (dest.has_error()) {
        const std::string err_msg = dest.error().message();
        dest.clear_error();
        return CodegenResult{
            false, {}, "Failed writing object file '" + obj_path + "': " + err_msg};
    }

    return CodegenResult{true, std::move(ir_str), {}};
}

LinkResult TelosLlvmBackend::link_executable(const std::string& obj_path,
                                             const std::string& exe_path) {
    auto validate_link_path = [](const std::string& path,
                                 std::string_view label) -> std::optional<std::string> {
        if (path.empty()) {
            return std::string(label) + " must not be empty";
        }
        if (path.find('\0') != std::string::npos) {
            return std::string(label) + " must not contain embedded NUL bytes";
        }
        if (path.front() == '-' || path.front() == '@') {
            return std::string(label) +
                   " must not start with '-' or '@' (disallowed linker flag or response file)";
        }
        return std::nullopt;
    };

    if (auto err = validate_link_path(obj_path, "Object path"); err.has_value()) {
        return LinkResult{false, std::move(*err)};
    }
    if (auto err = validate_link_path(exe_path, "Executable path"); err.has_value()) {
        return LinkResult{false, std::move(*err)};
    }

    int err_pipe[2] = {-1, -1};
    if (pipe(err_pipe) != 0) {
        return LinkResult{false, "Failed to create pipe for linker output capture"};
    }

    const pid_t pid = fork();
    if (pid < 0) {
        close(err_pipe[0]);
        close(err_pipe[1]);
        return LinkResult{false, "fork() failed while invoking linker"};
    }

    if (pid == 0) {
        close(err_pipe[0]);
        while (dup2(err_pipe[1], STDOUT_FILENO) < 0 && errno == EINTR) {}
        while (dup2(err_pipe[1], STDERR_FILENO) < 0 && errno == EINTR) {}
        close(err_pipe[1]);

        char* argv[] = {
            const_cast<char*>("cc"),
            const_cast<char*>(obj_path.c_str()),
            const_cast<char*>("-o"),
            const_cast<char*>(exe_path.c_str()),
            nullptr,
        };
        execvp("cc", argv);
        _exit(127);
    }

    close(err_pipe[1]);
    std::string err_buf;
    char chunk[4096];
    for (;;) {
        const ssize_t n = read(err_pipe[0], chunk, sizeof(chunk));
        if (n > 0) {
            err_buf.append(chunk, static_cast<size_t>(n));
        } else if (n == 0) {
            break;
        } else if (errno == EINTR) {
            continue;
        } else {
            break;
        }
    }
    close(err_pipe[0]);

    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            return LinkResult{false, "waitpid() failed while waiting for linker"};
        }
    }

    if (WIFEXITED(status) && WEXITSTATUS(status) == 0) {
        return LinkResult{true, {}};
    }

    std::string msg = "Linker 'cc' failed";
    if (WIFEXITED(status)) {
        msg += " with exit code " + std::to_string(WEXITSTATUS(status));
    } else if (WIFSIGNALED(status)) {
        msg += " with signal " + std::to_string(WTERMSIG(status));
    }
    if (!err_buf.empty()) {
        msg += ": " + err_buf;
    }
    return LinkResult{false, std::move(msg)};
}

JitRunResult TelosLlvmBackend::run_jit(const VerifiedTelosModule& verified,
                                       std::string_view entry_fn,
                                       const CodegenOptions& opts) {
    init_llvm_targets_once();

    const FuncDecl* target_fn = nullptr;
    for (const auto& fn : verified.module().functions) {
        if (fn.name == entry_fn) {
            target_fn = &fn;
            if (fn.export_c || fn.name == "main") {
                break;
            }
        }
    }
    if (target_fn == nullptr) {
        return JitRunResult{
            false, 0, "JIT entry function '" + std::string(entry_fn) + "' not found in module"};
    }
    if (!target_fn->params.empty()) {
        return JitRunResult{
            false,
            0,
            "JIT entry function '" + std::string(entry_fn) + "' expects " +
                std::to_string(target_fn->params.size()) +
                " parameters (v0.1 run_jit supports zero-arg functions only)"};
    }
    switch (target_fn->ret_type.kind) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
            break;
        default:
            return JitRunResult{
                false,
                0,
                "JIT entry function '" + std::string(entry_fn) + "' has unsupported return type '" +
                    std::string(type_to_string(target_fn->ret_type)) + "'"};
    }

    if (!opts.target_triple.empty()) {
        const llvm::Triple requested(opts.target_triple);
        const llvm::Triple host(llvm::sys::getDefaultTargetTriple());
        if (requested.getArch() != host.getArch()) {
            return JitRunResult{
                false,
                0,
                "Cannot JIT-execute non-host target architecture '" + opts.target_triple + "'"};
        }
    }

    auto jit_expected = llvm::orc::LLJITBuilder().create();
    if (!jit_expected) {
        return JitRunResult{false, 0, "Failed to initialize ORC LLJIT: " +
                                          llvm::toString(jit_expected.takeError())};
    }
    auto jit = std::move(*jit_expected);

    auto gen_expected = llvm::orc::DynamicLibrarySearchGenerator::GetForCurrentProcess(
        jit->getDataLayout().getGlobalPrefix());
    if (!gen_expected) {
        return JitRunResult{false, 0, "Failed to attach host process symbols to ORC JIT: " +
                                          llvm::toString(gen_expected.takeError())};
    }
    jit->getMainJITDylib().addGenerator(std::move(*gen_expected));

    const std::string jit_triple = jit->getTargetTriple().str();
    TargetSetup ts = create_target_machine(opts, jit_triple);
    if (!ts.ok) {
        return JitRunResult{false, 0, std::move(ts.error)};
    }

    auto ts_ctx = std::make_unique<llvm::LLVMContext>();
    ModuleLowerer::LowerResult lowered;
    {
        ModuleLowerer lowerer(verified,
                              *ts_ctx,
                              jit_triple,
                              ts.cpu,
                              jit->getDataLayout(),
                              opts.emit_node_metadata,
                              target_fn->id);
        lowered = lowerer.run();
    }
    if (!lowered.ok) {
        return JitRunResult{false, 0, std::move(lowered.error)};
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
        return JitRunResult{false, 0, std::move(opt_err)};
    }

    const auto name_it = lowered.fn_id_to_llvm_name.find(target_fn->id);
    if (name_it == lowered.fn_id_to_llvm_name.end()) {
        return JitRunResult{false, 0, "Failed to resolve lowered LLVM symbol name for entry function"};
    }
    const std::string lookup_name = name_it->second;

    if (auto add_err = jit->addIRModule(
            llvm::orc::ThreadSafeModule(std::move(lowered.module), std::move(ts_ctx)))) {
        return JitRunResult{false, 0, "Failed to add IR module to ORC JIT: " +
                                          llvm::toString(std::move(add_err))};
    }

    auto sym_expected = jit->lookup(lookup_name);
    if (!sym_expected) {
        return JitRunResult{false, 0, "Failed to look up JIT symbol '" + lookup_name + "': " +
                                          llvm::toString(sym_expected.takeError())};
    }

    const llvm::orc::ExecutorAddr addr = *sym_expected;
    int64_t exit_val = 0;
    switch (target_fn->ret_type.kind) {
        case TypeKind::Void: {
            auto fn_ptr = addr.toPtr<void (*)()>();
            fn_ptr();
            exit_val = 0;
            break;
        }
        case TypeKind::Bool: {
            auto fn_ptr = addr.toPtr<bool (*)()>();
            exit_val = fn_ptr() ? 1 : 0;
            break;
        }
        case TypeKind::I32: {
            auto fn_ptr = addr.toPtr<int32_t (*)()>();
            exit_val = static_cast<int64_t>(fn_ptr());
            break;
        }
        case TypeKind::I64: {
            auto fn_ptr = addr.toPtr<int64_t (*)()>();
            exit_val = fn_ptr();
            break;
        }
        case TypeKind::U8: {
            auto fn_ptr = addr.toPtr<uint8_t (*)()>();
            exit_val = static_cast<int64_t>(fn_ptr());
            break;
        }
        default:
            return JitRunResult{false, 0, "Unsupported JIT return type"};
    }

    std::fflush(stdout);
    return JitRunResult{true, exit_val, {}};
}

std::string TelosLlvmBackend::emit_c_header(const VerifiedTelosModule& verified) {
    CHeaderEmitter emitter(verified.module());
    return emitter.emit();
}

namespace {

struct ThunkBatchResult {
    bool ok = false;
    std::vector<ConcreteValue> values;
    std::string error;
};

ThunkBatchResult execute_thunks_jit(const VerifiedTelosModule& verified,
                                    const std::vector<ThunkSpec>& thunks,
                                    const CodegenOptions& opts) {
    ThunkBatchResult out;
    if (thunks.empty()) {
        out.ok = true;
        return out;
    }

    init_llvm_targets_once();

    if (!opts.target_triple.empty()) {
        const llvm::Triple requested(opts.target_triple);
        const llvm::Triple host(llvm::sys::getDefaultTargetTriple());
        if (requested.getArch() != host.getArch()) {
            out.error = "Cannot JIT-execute non-host target architecture '" + opts.target_triple + "'";
            return out;
        }
    }

    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(verified.module().functions.size());
    for (const auto& fn : verified.module().functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    auto jit_expected = llvm::orc::LLJITBuilder().create();
    if (!jit_expected) {
        out.error =
            "Failed to initialize ORC LLJIT: " + llvm::toString(jit_expected.takeError());
        return out;
    }
    auto jit = std::move(*jit_expected);

    auto gen_expected = llvm::orc::DynamicLibrarySearchGenerator::GetForCurrentProcess(
        jit->getDataLayout().getGlobalPrefix());
    if (!gen_expected) {
        out.error = "Failed to attach host process symbols to ORC JIT: " +
                    llvm::toString(gen_expected.takeError());
        return out;
    }
    jit->getMainJITDylib().addGenerator(std::move(*gen_expected));

    const std::string jit_triple = jit->getTargetTriple().str();
    TargetSetup ts = create_target_machine(opts, jit_triple);
    if (!ts.ok) {
        out.error = std::move(ts.error);
        return out;
    }

    auto ts_ctx = std::make_unique<llvm::LLVMContext>();
    ModuleLowerer::LowerResult lowered;
    {
        ModuleLowerer lowerer(verified,
                              *ts_ctx,
                              jit_triple,
                              ts.cpu,
                              jit->getDataLayout(),
                              opts.emit_node_metadata,
                              std::nullopt,
                              std::span<const ThunkSpec>(thunks));
        lowered = lowerer.run();
    }
    if (!lowered.ok) {
        out.error = std::move(lowered.error);
        return out;
    }

    std::string opt_err;
    if (!run_optimization_pipeline(*lowered.module, *ts.tm, opts.opt_level, opt_err)) {
        out.error = std::move(opt_err);
        return out;
    }

    if (auto add_err = jit->addIRModule(
            llvm::orc::ThreadSafeModule(std::move(lowered.module), std::move(ts_ctx)))) {
        out.error =
            "Failed to add IR module to ORC JIT: " + llvm::toString(std::move(add_err));
        return out;
    }

    out.values.reserve(thunks.size());
    for (const auto& thunk : thunks) {
        const auto fn_it = fn_by_id.find(thunk.target_fn_id);
        if (fn_it == fn_by_id.end()) {
            out.error = "Unknown target function '" + thunk.target_fn_id + "' during JIT thunk lookup";
            return out;
        }
        const FuncDecl& target_fn = *fn_it->second;

        auto sym_expected = jit->lookup(thunk.thunk_name);
        if (!sym_expected) {
            out.error = "Failed to look up JIT test thunk '" + thunk.thunk_name + "': " +
                        llvm::toString(sym_expected.takeError());
            return out;
        }

        const llvm::orc::ExecutorAddr addr = *sym_expected;
        ConcreteValue val;
        val.kind = target_fn.ret_type.kind;
        if (target_fn.ret_type.kind == TypeKind::StrZ) {
            auto fn_ptr = addr.toPtr<const char* (*)()>();
            const char* raw_ptr = fn_ptr();
            if (raw_ptr == nullptr) {
                val.str_is_null = true;
            } else {
                val.str_val = std::string(raw_ptr);
            }
        } else {
            auto fn_ptr = addr.toPtr<int64_t (*)()>();
            const int64_t raw = fn_ptr();
            switch (target_fn.ret_type.kind) {
                case TypeKind::Void:
                    break;
                case TypeKind::Bool:
                    val.bool_val = (raw != 0);
                    break;
                case TypeKind::U8:
                    val.u8_val = static_cast<uint8_t>(static_cast<uint64_t>(raw) & 0xFFULL);
                    break;
                case TypeKind::I32:
                    val.i32_val = static_cast<int32_t>(raw);
                    break;
                case TypeKind::I64:
                    val.i64_val = raw;
                    break;
                default:
                    out.error = "Unsupported return type in JIT test thunk execution";
                    return out;
            }
        }
        out.values.push_back(std::move(val));
    }

    std::fflush(stdout);
    out.ok = true;
    return out;
}

}  // namespace

TestSuiteRunResult TelosLlvmBackend::run_tests_jit(const VerifiedTelosModule& verified,
                                                   const CodegenOptions& opts) {
    TestSuiteRunResult res;
    const TelosModule& mod = verified.module();
    res.coverage = TelosTestEngine::audit_and_measure_coverage(mod, /*require_path_complete=*/false).coverage;

    if (mod.tests.empty()) {
        res.ok = true;
        return res;
    }

    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(mod.functions.size());
    for (const auto& fn : mod.functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    std::vector<ThunkSpec> thunks;
    thunks.reserve(mod.tests.size());
    for (size_t i = 0; i < mod.tests.size(); ++i) {
        const auto& t = mod.tests[i];
        thunks.push_back(ThunkSpec{
            "__telos_test_thunk_" + std::to_string(i),
            t.target_fn_id,
            t.args,
        });
    }

    const ThunkBatchResult batch = execute_thunks_jit(verified, thunks, opts);
    if (!batch.ok) {
        res.ok = false;
        res.error = batch.error;
        return res;
    }

    res.results.reserve(mod.tests.size());
    for (size_t i = 0; i < mod.tests.size(); ++i) {
        const TestDecl& test = mod.tests[i];
        const ConcreteValue& actual = batch.values[i];

        TestCaseResult tc;
        tc.test_id = test.id;
        tc.target_fn_id = test.target_fn_id;
        tc.actual_str = format_concrete_value(actual);

        const auto fn_it = fn_by_id.find(test.target_fn_id);
        if (fn_it == fn_by_id.end()) {
            tc.passed = false;
            tc.error = "Unknown target function '" + test.target_fn_id + "'";
        } else {
            const FuncDecl& target_fn = *fn_it->second;
            if (target_fn.ret_type.kind == TypeKind::Void) {
                tc.expected_str = "void";
                tc.passed = !test.expected_ret.has_value();
                if (!tc.passed) {
                    tc.error = "Void function test unexpectedly specified expected_ret";
                }
            } else if (!test.expected_ret.has_value()) {
                tc.expected_str = "<missing>";
                tc.passed = false;
                tc.error = "Missing expected_ret for non-void function";
            } else {
                const auto expected = eval_test_literal_concrete(*test.expected_ret, target_fn.ret_type);
                if (!expected.has_value()) {
                    tc.expected_str = "<invalid>";
                    tc.passed = false;
                    tc.error = "Invalid expected_ret literal";
                } else {
                    tc.expected_str = format_concrete_value(*expected);
                    tc.passed = concrete_values_equal(actual, *expected);
                    if (!tc.passed) {
                        tc.error = "Expected " + tc.expected_str + ", got " + tc.actual_str;
                    }
                }
            }
        }

        if (tc.passed) {
            ++res.passed_tests;
        } else {
            ++res.failed_tests;
        }
        res.results.push_back(std::move(tc));
    }

    res.ok = (res.failed_tests == 0);
    return res;
}

TestSynthesisResult TelosLlvmBackend::synthesize_tests_jit(const VerifiedTelosModule& verified,
                                                           std::string_view fn_filter,
                                                           const CodegenOptions& opts) {
    TestSynthesisResult res;
    const TelosModule& mod = verified.module();
    res.before_coverage =
        TelosTestEngine::audit_and_measure_coverage(mod, /*require_path_complete=*/false).coverage;

    const std::vector<CandidateTestInput> candidates =
        TelosTestEngine::synthesize_missing_inputs(mod, fn_filter);
    if (candidates.empty()) {
        res.after_coverage = res.before_coverage;
        res.ok = true;
        return res;
    }

    std::vector<ThunkSpec> thunks;
    thunks.reserve(candidates.size());
    for (size_t i = 0; i < candidates.size(); ++i) {
        thunks.push_back(ThunkSpec{
            "__telos_test_thunk_" + std::to_string(i),
            candidates[i].target_fn_id,
            candidates[i].args,
        });
    }

    const ThunkBatchResult batch = execute_thunks_jit(verified, thunks, opts);
    if (!batch.ok) {
        res.ok = false;
        res.error = batch.error;
        return res;
    }

    res.synthesized_tests.reserve(candidates.size());
    for (size_t i = 0; i < candidates.size(); ++i) {
        const auto& cand = candidates[i];
        const ConcreteValue& observed = batch.values[i];

        std::optional<Expr> observed_expr;
        switch (observed.kind) {
            case TypeKind::Void:
                observed_expr = std::nullopt;
                break;
            case TypeKind::Bool:
                observed_expr = Expr::make_bool(observed.bool_val);
                break;
            case TypeKind::I32:
                observed_expr = Expr::make_i32(observed.i32_val);
                break;
            case TypeKind::I64:
                observed_expr = Expr::make_i64(observed.i64_val);
                break;
            case TypeKind::U8:
                observed_expr = Expr::make_i32(static_cast<int32_t>(observed.u8_val));
                break;
            case TypeKind::StrZ:
                if (observed.str_is_null) {
                    res.ok = false;
                    res.error = "JIT thunk returned null pointer for StrZ function '" +
                                cand.target_fn_id + "' while synthesizing test '" +
                                cand.suggested_id + "'";
                    return res;
                }
                observed_expr = Expr::make_str_z(observed.str_val);
                break;
            default:
                res.ok = false;
                res.error = "Unsupported return type while synthesizing test '" +
                            cand.suggested_id + "'";
                return res;
        }

        if (!TelosTestEngine::check_ensures_for_concrete_io(
                mod, cand.target_fn_id, cand.args, observed_expr)) {
            res.ok = false;
            res.error = "Synthesized test '" + cand.suggested_id +
                        "' observed JIT output that disagrees with ensures contract of '" +
                        cand.target_fn_id + "'";
            return res;
        }

        res.synthesized_tests.push_back(TestDecl{
            cand.suggested_id,
            cand.target_fn_id,
            cand.args,
            std::move(observed_expr),
            /*synthesized=*/true,
        });
    }

    TelosModule augmented = mod;
    for (const auto& st : res.synthesized_tests) {
        augmented.tests.push_back(st);
    }
    res.after_coverage =
        TelosTestEngine::audit_and_measure_coverage(augmented, /*require_path_complete=*/false)
            .coverage;
    res.ok = true;
    return res;
}

}  // namespace telos
