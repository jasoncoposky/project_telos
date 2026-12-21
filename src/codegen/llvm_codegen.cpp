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
    const auto cg_opt = (opts.opt_level == OptLevel::O2)
                            ? llvm::CodeGenOptLevel::Default
                            : llvm::CodeGenOptLevel::None;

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
        if (!declare_externs() || !declare_functions() || !lower_function_bodies() ||
            !emit_test_thunks()) {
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
    struct VarSlot {
        llvm::AllocaInst* alloca = nullptr;
        llvm::Type* llvm_type = nullptr;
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

    llvm::Type* lower_type(TelosType t) {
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
                return llvm::PointerType::getUnqual(ctx_);
            default:
                set_error("Unsupported TelosType in LLVM lowering: " +
                          std::string(type_to_string(t)));
                return nullptr;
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
            llvm::Type* ret_ty = lower_type(ext.ret_type);
            if (ret_ty == nullptr) {
                return false;
            }
            std::vector<llvm::Type*> param_tys;
            param_tys.reserve(ext.params.size());
            for (const auto& p : ext.params) {
                llvm::Type* pty = lower_type(p.type);
                if (pty == nullptr) {
                    return false;
                }
                param_tys.push_back(pty);
            }

            auto* fty = llvm::FunctionType::get(ret_ty, param_tys, /*isVarArg=*/false);
            auto* fn = llvm::Function::Create(
                fty, llvm::Function::ExternalLinkage, ext.c_name, llvm_mod_.get());
            fn->addFnAttr(llvm::Attribute::NoUnwind);
            fn->addFnAttr("target-cpu", cpu_);

            if (needs_zext_abi(ext.ret_type.kind)) {
                fn->addRetAttr(llvm::Attribute::ZExt);
            }

            for (unsigned i = 0; i < ext.params.size(); ++i) {
                const TypeKind pk = ext.params[i].type.kind;
                if (needs_zext_abi(pk)) {
                    fn->addParamAttr(i, llvm::Attribute::ZExt);
                }
                if (pk == TypeKind::StrZ) {
                    fn->addParamAttr(i, llvm::Attribute::ReadOnly);
                    fn->addParamAttr(i, llvm::Attribute::NoUndef);
                }
            }

            callee_map_[ext.id] = fn;
        }
        return true;
    }

    bool declare_functions() {
        llvm_functions_.resize(mod_ir_.functions.size(), nullptr);
        for (size_t i = 0; i < mod_ir_.functions.size(); ++i) {
            const auto& fn_decl = mod_ir_.functions[i];
            llvm::Type* ret_ty = lower_type(fn_decl.ret_type);
            if (ret_ty == nullptr) {
                return false;
            }
            std::vector<llvm::Type*> param_tys;
            param_tys.reserve(fn_decl.params.size());
            for (const auto& p : fn_decl.params) {
                llvm::Type* pty = lower_type(p.type);
                if (pty == nullptr) {
                    return false;
                }
                param_tys.push_back(pty);
            }

            const bool is_external =
                fn_decl.export_c || fn_decl.name == "main" ||
                (force_external_fn_id_.has_value() && fn_decl.id == *force_external_fn_id_);
            const auto linkage = is_external ? llvm::Function::ExternalLinkage
                                             : llvm::Function::InternalLinkage;
            const std::string llvm_sym_name =
                is_external ? fn_decl.name : ("__telos_internal_" + fn_decl.id);

            auto* fty = llvm::FunctionType::get(ret_ty, param_tys, /*isVarArg=*/false);
            auto* fn = llvm::Function::Create(fty, linkage, llvm_sym_name, llvm_mod_.get());
            fn->addFnAttr(llvm::Attribute::NoUnwind);
            fn->addFnAttr("target-cpu", cpu_);

            if (needs_zext_abi(fn_decl.ret_type.kind)) {
                fn->addRetAttr(llvm::Attribute::ZExt);
            }
            for (unsigned p_i = 0; p_i < fn_decl.params.size(); ++p_i) {
                if (needs_zext_abi(fn_decl.params[p_i].type.kind)) {
                    fn->addParamAttr(p_i, llvm::Attribute::ZExt);
                }
            }

            unsigned idx = 0;
            for (auto& arg : fn->args()) {
                arg.setName(fn_decl.params[idx++].name);
            }

            if (emit_node_metadata_) {
                if (auto it = verified_.symbol_id_to_node_id().find(fn_decl.id);
                    it != verified_.symbol_id_to_node_id().end()) {
                    fn->setMetadata(telos_node_md_kind_, make_node_md(it->second));
                }
            }

            llvm_functions_[i] = fn;
            callee_map_[fn_decl.id] = fn;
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

    llvm::Value* lower_expr(const Expr& expr,
                            llvm::Function* cur_fn,
                            const ScopeStack& scopes,
                            uint32_t depth) {
        if (depth > kMaxIrDepth) {
            set_error("Expression nesting depth exceeds kMaxIrDepth");
            return nullptr;
        }
        return std::visit(
            [&](const auto& node) -> llvm::Value* {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    return llvm::ConstantInt::getBool(ctx_, node.value);
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    return llvm::ConstantInt::getSigned(llvm::Type::getInt32Ty(ctx_), node.value);
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    return llvm::ConstantInt::getSigned(llvm::Type::getInt64Ty(ctx_), node.value);
                } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                    return intern_string_literal(node.value);
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    const VarSlot* slot = lookup_var(scopes, node.name);
                    if (slot == nullptr) {
                        set_error("Undeclared variable during LLVM lowering: " + node.name);
                        return nullptr;
                    }
                    return tag(builder_.CreateLoad(slot->llvm_type, slot->alloca, node.name));
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) {
                        set_error("Null unary operand during LLVM lowering");
                        return nullptr;
                    }
                    llvm::Value* operand = lower_expr(*node.operand, cur_fn, scopes, depth + 1);
                    if (operand == nullptr) {
                        return nullptr;
                    }
                    switch (node.op) {
                        case UnaryOp::Neg:
                            return tag(builder_.CreateNeg(operand, "neg"));
                        case UnaryOp::Not:
                            return tag(builder_.CreateNot(operand, "lnot"));
                    }
                    set_error("Unknown UnaryOp during LLVM lowering");
                    return nullptr;
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (!node.lhs || !node.rhs) {
                        set_error("Null binary operand during LLVM lowering");
                        return nullptr;
                    }
                    if (node.op == BinaryOp::And || node.op == BinaryOp::Or) {
                        const bool is_and = (node.op == BinaryOp::And);
                        llvm::Value* lhs_val = lower_expr(*node.lhs, cur_fn, scopes, depth + 1);
                        if (lhs_val == nullptr) {
                            return nullptr;
                        }
                        llvm::BasicBlock* lhs_bb = builder_.GetInsertBlock();
                        llvm::BasicBlock* rhs_bb =
                            llvm::BasicBlock::Create(ctx_, is_and ? "land.rhs" : "lor.rhs", cur_fn);
                        llvm::BasicBlock* end_bb =
                            llvm::BasicBlock::Create(ctx_, is_and ? "land.end" : "lor.end", cur_fn);

                        if (is_and) {
                            tag(builder_.CreateCondBr(lhs_val, rhs_bb, end_bb));
                        } else {
                            tag(builder_.CreateCondBr(lhs_val, end_bb, rhs_bb));
                        }

                        builder_.SetInsertPoint(rhs_bb);
                        llvm::Value* rhs_val = lower_expr(*node.rhs, cur_fn, scopes, depth + 1);
                        if (rhs_val == nullptr) {
                            return nullptr;
                        }
                        llvm::BasicBlock* rhs_end_bb = builder_.GetInsertBlock();
                        tag(builder_.CreateBr(end_bb));

                        builder_.SetInsertPoint(end_bb);
                        llvm::PHINode* phi =
                            tag(builder_.CreatePHI(llvm::Type::getInt1Ty(ctx_), 2,
                                                   is_and ? "land" : "lor"));
                        phi->addIncoming(llvm::ConstantInt::getBool(ctx_, !is_and), lhs_bb);
                        phi->addIncoming(rhs_val, rhs_end_bb);
                        return phi;
                    }

                    llvm::Value* lhs_val = lower_expr(*node.lhs, cur_fn, scopes, depth + 1);
                    if (lhs_val == nullptr) {
                        return nullptr;
                    }
                    llvm::Value* rhs_val = lower_expr(*node.rhs, cur_fn, scopes, depth + 1);
                    if (rhs_val == nullptr) {
                        return nullptr;
                    }

                    switch (node.op) {
                        case BinaryOp::Add:
                            return tag(builder_.CreateAdd(lhs_val, rhs_val, "add"));
                        case BinaryOp::Sub:
                            return tag(builder_.CreateSub(lhs_val, rhs_val, "sub"));
                        case BinaryOp::Mul:
                            return tag(builder_.CreateMul(lhs_val, rhs_val, "mul"));
                        case BinaryOp::Div:
                            return tag(builder_.CreateSDiv(lhs_val, rhs_val, "sdiv"));
                        case BinaryOp::Eq:
                            return tag(builder_.CreateICmpEQ(lhs_val, rhs_val, "eq"));
                        case BinaryOp::Neq:
                            return tag(builder_.CreateICmpNE(lhs_val, rhs_val, "ne"));
                        case BinaryOp::Lt:
                            return tag(builder_.CreateICmpSLT(lhs_val, rhs_val, "slt"));
                        case BinaryOp::Lte:
                            return tag(builder_.CreateICmpSLE(lhs_val, rhs_val, "sle"));
                        case BinaryOp::Gt:
                            return tag(builder_.CreateICmpSGT(lhs_val, rhs_val, "sgt"));
                        case BinaryOp::Gte:
                            return tag(builder_.CreateICmpSGE(lhs_val, rhs_val, "sge"));
                        case BinaryOp::And:
                        case BinaryOp::Or:
                            break;
                    }
                    set_error("Unknown BinaryOp during LLVM lowering");
                    return nullptr;
                } else if constexpr (std::is_same_v<T, Expr::Call>) {
                    auto it = callee_map_.find(node.callee_id);
                    if (it == callee_map_.end()) {
                        set_error("Unknown callee_id during LLVM lowering: " + node.callee_id);
                        return nullptr;
                    }
                    llvm::Function* callee = it->second;
                    std::vector<llvm::Value*> arg_vals;
                    arg_vals.reserve(node.args.size());
                    for (const auto& arg : node.args) {
                        llvm::Value* v = lower_expr(arg, cur_fn, scopes, depth + 1);
                        if (v == nullptr) {
                            return nullptr;
                        }
                        arg_vals.push_back(v);
                    }
                    if (arg_vals.size() != callee->arg_size()) {
                        set_error("Argument count mismatch calling " + node.callee_id);
                        return nullptr;
                    }
                    if (callee->getReturnType()->isVoidTy()) {
                        return tag(builder_.CreateCall(callee, arg_vals));
                    }
                    return tag(builder_.CreateCall(callee, arg_vals, "call"));
                } else {
                    (void)node;
                    set_error("Unsupported TelosIR v0.3 expression in LLVM lowering");
                    return nullptr;
                }
            },
            expr.node);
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
                // Skip unreachable trailing statements after Return / full-terminating If.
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
                            init_val = lower_expr(*node.init, cur_fn, scopes, depth + 1);
                            if (init_val == nullptr) {
                                return false;
                            }
                        }
                        llvm::AllocaInst* alloca = create_entry_alloca(cur_fn, var_ty, node.name);
                        if (init_val != nullptr) {
                            tag(builder_.CreateStore(init_val, alloca));
                        }
                        scopes.back()[node.name] = VarSlot{alloca, var_ty};
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        llvm::Value* val = lower_expr(node.value, cur_fn, scopes, depth + 1);
                        if (val == nullptr) {
                            return false;
                        }
                        const VarSlot* slot = lookup_var(scopes, node.name);
                        if (slot == nullptr) {
                            set_error("Assignment to undeclared variable during LLVM lowering: " +
                                      node.name);
                            return false;
                        }
                        tag(builder_.CreateStore(val, slot->alloca));
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        llvm::Value* cond_val = lower_expr(node.cond, cur_fn, scopes, depth + 1);
                        if (cond_val == nullptr) {
                            return false;
                        }
                        llvm::BasicBlock* then_bb =
                            llvm::BasicBlock::Create(ctx_, "if.then", cur_fn);
                        llvm::BasicBlock* else_bb =
                            llvm::BasicBlock::Create(ctx_, "if.else", cur_fn);
                        llvm::BasicBlock* merge_bb = llvm::BasicBlock::Create(ctx_, "if.end");

                        tag(builder_.CreateCondBr(cond_val, then_bb, else_bb));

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
                            llvm::Value* cond_val = lower_expr(node.cond, cur_fn, scopes, depth + 1);
                            if (cond_val == nullptr) {
                                return false;
                            }
                            tag(builder_.CreateCondBr(cond_val, body_bb, end_bb));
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
                    } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                        if (node.value.has_value()) {
                            llvm::Value* rv = lower_expr(*node.value, cur_fn, scopes, depth + 1);
                            if (rv == nullptr) {
                                return false;
                            }
                            tag(builder_.CreateRet(rv));
                        } else {
                            tag(builder_.CreateRetVoid());
                        }
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        llvm::Value* v = lower_expr(node.expr, cur_fn, scopes, depth + 1);
                        return v != nullptr;
                    } else {
                        (void)node;
                        set_error("Unsupported TelosIR v0.3 statement in LLVM lowering");
                        return false;
                    }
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
            const std::string fn_path = "$.functions[" + std::to_string(i) + "]";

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

            unsigned p_idx = 0;
            for (auto& arg : fn->args()) {
                const auto& p = fn_decl.params[p_idx];
                const std::string p_path = fn_path + ".params[" + std::to_string(p_idx) + "]";
                MdScopeGuard param_md_guard(current_md_, md_for_path(p_path, fn_md));
                llvm::AllocaInst* alloca = create_entry_alloca(fn, arg.getType(), p.name);
                tag(builder_.CreateStore(&arg, alloca));
                scopes.back()[p.name] = VarSlot{alloca, arg.getType()};
                ++p_idx;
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

    unsigned telos_node_md_kind_ = 0;
    llvm::MDNode* current_md_ = nullptr;
    std::unordered_map<std::string, insight::NodeId> json_path_to_node_id_;

    std::unique_ptr<llvm::Module> llvm_mod_;
    std::vector<llvm::Function*> llvm_functions_;
    std::unordered_map<std::string, llvm::Function*> callee_map_;
    std::unordered_map<std::string, std::string> fn_id_to_llvm_name_;
    std::map<std::string, llvm::GlobalVariable*> string_pool_;
    std::string error_;
};

bool run_optimization_pipeline(llvm::Module& mod,
                               llvm::TargetMachine& tm,
                               OptLevel opt_level,
                               std::string& error_out) {
    if (opt_level == OptLevel::O2) {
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

        llvm::ModulePassManager MPM =
            PB.buildPerModuleDefaultPipeline(llvm::OptimizationLevel::O2);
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

std::string_view c_abi_type_name(const TelosType& t) noexcept {
    switch (t.kind) {
        case TypeKind::Void: return "void";
        case TypeKind::Bool: return "bool";
        case TypeKind::I32:  return "int32_t";
        case TypeKind::I64:  return "int64_t";
        case TypeKind::U8:   return "uint8_t";
        case TypeKind::StrZ: return "const char*";
        default:             return "void";
    }
}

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
    std::ostringstream oss;
    oss << "#pragma once\n"
        << "#include <stdbool.h>\n"
        << "#include <stdint.h>\n"
        << "\n"
        << "#ifdef __cplusplus\n"
        << "extern \"C\" {\n"
        << "#endif\n"
        << "\n";

    for (const auto& fn : verified.module().functions) {
        if (!fn.export_c || fn.name == "main") {
            continue;
        }
        oss << c_abi_type_name(fn.ret_type) << ' ' << fn.name << '(';
        if (fn.params.empty()) {
            oss << "void";
        } else {
            for (size_t i = 0; i < fn.params.size(); ++i) {
                if (i > 0) {
                    oss << ", ";
                }
                oss << c_abi_type_name(fn.params[i].type) << ' ' << fn.params[i].name;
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
