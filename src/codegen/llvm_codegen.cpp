#include "telos/llvm_codegen.hpp"

#include "codegen_internal.hpp"
#include "telos/codec.hpp"

#include <llvm/ADT/APSInt.h>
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
#include <llvm/IR/Intrinsics.h>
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
#include <bit>
#include <cerrno>
#include <charconv>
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
    uint32_t u32_val = 0;
    uint64_t u64_val = 0;
    float f32_val = 0.0f;
    double f64_val = 0.0;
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
    if (const auto* lit_u32 = std::get_if<Expr::LitU32>(&expr.node)) {
        if (expected_type.kind != TypeKind::U32) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::U32;
        v.u32_val = lit_u32->value;
        return v;
    }
    if (const auto* lit_u64 = std::get_if<Expr::LitU64>(&expr.node)) {
        if (expected_type.kind != TypeKind::U64) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::U64;
        v.u64_val = lit_u64->value;
        return v;
    }
    if (const auto* lit_f32 = std::get_if<Expr::LitF32>(&expr.node)) {
        if (expected_type.kind != TypeKind::F32) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::F32;
        v.f32_val = lit_f32->value;
        return v;
    }
    if (const auto* lit_f64 = std::get_if<Expr::LitF64>(&expr.node)) {
        if (expected_type.kind != TypeKind::F64) {
            return std::nullopt;
        }
        ConcreteValue v;
        v.kind = TypeKind::F64;
        v.f64_val = lit_f64->value;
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
            if (const auto* inner_f32 = std::get_if<Expr::LitF32>(&unary->operand->node)) {
                if (expected_type.kind != TypeKind::F32) {
                    return std::nullopt;
                }
                ConcreteValue v;
                v.kind = TypeKind::F32;
                v.f32_val = -inner_f32->value;
                return v;
            }
            if (const auto* inner_f64 = std::get_if<Expr::LitF64>(&unary->operand->node)) {
                if (expected_type.kind != TypeKind::F64) {
                    return std::nullopt;
                }
                ConcreteValue v;
                v.kind = TypeKind::F64;
                v.f64_val = -inner_f64->value;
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
        case TypeKind::U32:
            return std::to_string(v.u32_val);
        case TypeKind::U64:
            return std::to_string(v.u64_val);
        case TypeKind::F32: {
            char buf[64];
            auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v.f32_val);
            return (ec == std::errc{}) ? std::string(buf, ptr) : std::to_string(v.f32_val);
        }
        case TypeKind::F64: {
            char buf[64];
            auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v.f64_val);
            return (ec == std::errc{}) ? std::string(buf, ptr) : std::to_string(v.f64_val);
        }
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
        case TypeKind::U32:
            return a.u32_val == b.u32_val;
        case TypeKind::U64:
            return a.u64_val == b.u64_val;
        case TypeKind::F32:
            return std::bit_cast<uint32_t>(a.f32_val) == std::bit_cast<uint32_t>(b.f32_val);
        case TypeKind::F64:
            return std::bit_cast<uint64_t>(a.f64_val) == std::bit_cast<uint64_t>(b.f64_val);
        case TypeKind::StrZ:
            return !a.str_is_null && !b.str_is_null && a.str_val == b.str_val;
        default:
            return false;
    }
}

using codegen_detail::is_aggregate_telos_type;
using codegen_detail::mangle_type_injective;
using codegen_detail::unwrap_own;

constexpr bool is_signed_int_kind(TypeKind k) noexcept {
    return k == TypeKind::I32 || k == TypeKind::I64;
}

constexpr bool is_unsigned_int_kind(TypeKind k) noexcept {
    return k == TypeKind::U8 || k == TypeKind::U32 || k == TypeKind::U64;
}

constexpr bool is_float_kind(TypeKind k) noexcept {
    return k == TypeKind::F32 || k == TypeKind::F64;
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
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    count += count_while_in_stmts(node.body);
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
            } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                 std::is_same_v<T, Expr::Spawn>) {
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
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew>) {
                if (node.value) collect_callees_in_expr(*node.value, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
                if (node.index) collect_callees_in_expr(*node.index, out);
            } else if constexpr (std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast>) {
                if (node.operand) collect_callees_in_expr(*node.operand, out);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                if (node.len) collect_callees_in_expr(*node.len, out);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) collect_callees_in_expr(*node.buf, out);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                if (node.init) collect_callees_in_expr(*node.init, out);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                if (node.target) collect_callees_in_expr(*node.target, out);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                if (node.target) collect_callees_in_expr(*node.target, out);
                if (node.delta) collect_callees_in_expr(*node.delta, out);
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                if (node.target) collect_callees_in_expr(*node.target, out);
                if (node.expected) collect_callees_in_expr(*node.expected, out);
                if (node.desired) collect_callees_in_expr(*node.desired, out);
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
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    collect_callees_in_expr(node.index, out);
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_callees_in_expr(node.target, out);
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_callees_in_expr(node.mutex_expr, out);
                    collect_callees_in_stmts(node.body, out);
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

bool type_contains_mutex_impl(const TelosType& t,
                              const std::unordered_map<std::string, const StructDecl*>& structs,
                              const std::unordered_map<std::string, const EnumDecl*>& enums,
                              std::unordered_set<std::string>& visited) {
    switch (t.kind) {
        case TypeKind::Mutex:
            return true;
        case TypeKind::Own:
        case TypeKind::Box:
        case TypeKind::Buf:
            return t.elem != nullptr &&
                   type_contains_mutex_impl(*t.elem, structs, enums, visited);
        case TypeKind::Result:
            return (t.elem != nullptr &&
                    type_contains_mutex_impl(*t.elem, structs, enums, visited)) ||
                   (t.err_type != nullptr &&
                    type_contains_mutex_impl(*t.err_type, structs, enums, visited));
        case TypeKind::Struct: {
            if (!visited.insert("S:" + t.name).second) {
                return false;
            }
            auto it = structs.find(t.name);
            bool res = false;
            if (it != structs.end()) {
                for (const auto& f : it->second->fields) {
                    if (type_contains_mutex_impl(f.type, structs, enums, visited)) {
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
                        type_contains_mutex_impl(*v.payload, structs, enums, visited)) {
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

bool type_contains_mutex(const TelosType& t,
                         const std::unordered_map<std::string, const StructDecl*>& structs,
                         const std::unordered_map<std::string, const EnumDecl*>& enums) {
    std::unordered_set<std::string> visited;
    return type_contains_mutex_impl(t, structs, enums, visited);
}

bool expr_touches_mutex(const Expr& expr,
                        const std::unordered_map<std::string, const StructDecl*>& structs,
                        const std::unordered_map<std::string, const EnumDecl*>& enums) {
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast>) {
                return node.operand && expr_touches_mutex(*node.operand, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_touches_mutex(*node.lhs, structs, enums)) ||
                       (node.rhs && expr_touches_mutex(*node.rhs, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::Call> ||
                                 std::is_same_v<T, Expr::Spawn>) {
                for (const auto& arg : node.args) {
                    if (expr_touches_mutex(arg, structs, enums)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    if (expr_touches_mutex(fv, structs, enums)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_touches_mutex(*node.base, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload && expr_touches_mutex(*node.payload, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                return type_contains_mutex(node.ok_type, structs, enums) ||
                       type_contains_mutex(node.err_type, structs, enums) ||
                       (node.value && expr_touches_mutex(*node.value, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                return type_contains_mutex(node.elem_type, structs, enums) ||
                       (node.value && expr_touches_mutex(*node.value, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                return type_contains_mutex(node.elem_type, structs, enums) ||
                       (node.len && expr_touches_mutex(*node.len, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice && expr_touches_mutex(*node.slice, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_touches_mutex(*node.buf, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_touches_mutex(*node.slice, structs, enums)) ||
                       (node.index && expr_touches_mutex(*node.index, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                return node.init && expr_touches_mutex(*node.init, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target && expr_touches_mutex(*node.target, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                return (node.target && expr_touches_mutex(*node.target, structs, enums)) ||
                       (node.delta && expr_touches_mutex(*node.delta, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target && expr_touches_mutex(*node.target, structs, enums)) ||
                       (node.expected && expr_touches_mutex(*node.expected, structs, enums)) ||
                       (node.desired && expr_touches_mutex(*node.desired, structs, enums));
            }
            return false;
        },
        expr.node);
}

bool stmts_touch_mutex(const std::vector<Stmt>& stmts,
                       const std::unordered_map<std::string, const StructDecl*>& structs,
                       const std::unordered_map<std::string, const EnumDecl*>& enums) {
    for (const auto& s : stmts) {
        const bool hit = std::visit(
            [&](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return type_contains_mutex(node.type, structs, enums) ||
                           (node.init.has_value() && expr_touches_mutex(*node.init, structs, enums));
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    return expr_touches_mutex(node.value, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return expr_touches_mutex(node.index, structs, enums) ||
                           expr_touches_mutex(node.value, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_touches_mutex(node.target, structs, enums) ||
                           expr_touches_mutex(node.value, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_touches_mutex(node.cond, structs, enums) ||
                           stmts_touch_mutex(node.then_body, structs, enums) ||
                           stmts_touch_mutex(node.else_body, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    return expr_touches_mutex(node.cond, structs, enums) ||
                           stmts_touch_mutex(node.body, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_touches_mutex(node.scrutinee, structs, enums)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_touch_mutex(arm.body, structs, enums)) return true;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_touches_mutex(*node.value, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_touches_mutex(node.expr, structs, enums);
                }
                return false;
            },
            s.node);
        if (hit) {
            return true;
        }
    }
    return false;
}

void compute_call_graph_facts(const TelosModule& mod,
                              const std::unordered_map<std::string, const StructDecl*>& structs,
                              const std::unordered_map<std::string, const EnumDecl*>& enums,
                              const std::unordered_set<std::string>& loops_proved_fn_ids,
                              std::unordered_set<std::string>& cyclic_fn_ids,
                              std::unordered_set<std::string>& calls_extern_fn_ids,
                              std::unordered_set<std::string>& reaches_unproved_while_fn_ids,
                              std::unordered_set<std::string>& touches_mutex_fn_ids) {
    std::unordered_set<std::string> extern_ids;
    extern_ids.reserve(mod.externs.size());
    for (const auto& ext : mod.externs) {
        extern_ids.insert(ext.id);
    }

    std::unordered_set<std::string> local_while_fn_ids;
    std::unordered_set<std::string> local_mutex_fn_ids;
    std::unordered_map<std::string, std::unordered_set<std::string>> adj;
    adj.reserve(mod.functions.size());
    for (const auto& fn : mod.functions) {
        if (count_while_in_stmts(fn.body) > 0) {
            local_while_fn_ids.insert(fn.id);
        }
        bool has_local_mutex = type_contains_mutex(fn.ret_type, structs, enums) ||
                               stmts_touch_mutex(fn.body, structs, enums);
        if (!has_local_mutex) {
            for (const auto& p : fn.params) {
                if (type_contains_mutex(p.type, structs, enums)) {
                    has_local_mutex = true;
                    break;
                }
            }
        }
        if (has_local_mutex) {
            local_mutex_fn_ids.insert(fn.id);
        }
        std::unordered_set<std::string> callees;
        collect_callees_in_stmts(fn.body, callees);
        adj.emplace(fn.id, std::move(callees));
    }

    // For each function, DFS to see if it can reach a cycle, an extern call, an unproved while loop,
    // or any Mutex<T> construction/drop (which invokes external pthread_mutex_destroy).
    for (const auto& fn : mod.functions) {
        std::unordered_set<std::string> visited;
        std::unordered_set<std::string> on_stack;
        bool reaches_cycle = false;
        bool reaches_extern = false;
        bool reaches_unproved_while = false;
        bool reaches_mutex = false;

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
            if (local_while_fn_ids.contains(cur) && !loops_proved_fn_ids.contains(cur)) {
                reaches_unproved_while = true;
            }
            if (local_mutex_fn_ids.contains(cur)) {
                reaches_mutex = true;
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
        if (reaches_unproved_while) {
            reaches_unproved_while_fn_ids.insert(fn.id);
        }
        if (reaches_mutex) {
            touches_mutex_fn_ids.insert(fn.id);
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
        case TypeKind::Mutex:
        case TypeKind::Atomic:
        case TypeKind::ThreadHandle:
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
            return false;
        case TypeKind::Box:
        case TypeKind::Buf:
        case TypeKind::Mutex:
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
        u.kind == TypeKind::Mutex || u.kind == TypeKind::Atomic) {
        return true;
    }
    std::unordered_set<std::string> visited;
    return type_needs_drop_impl(t, structs, enums, visited);
}

bool type_contains_interior_mutability_impl(
    const TelosType& t,
    const std::unordered_map<std::string, const StructDecl*>& structs,
    const std::unordered_map<std::string, const EnumDecl*>& enums,
    std::unordered_set<std::string>& visited) {
    switch (t.kind) {
        case TypeKind::Mutex:
        case TypeKind::Atomic:
            return true;
        case TypeKind::Own:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::Box:
        case TypeKind::Buf:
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
            bool res = false;
            if (it != structs.end()) {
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
            bool res = false;
            if (it != enums.end()) {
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
        target_triple_ = target_triple;

        const llvm::Triple parsed_triple(target_triple);
        is_x86_64_sysv_ =
            (parsed_triple.getArch() == llvm::Triple::x86_64 && !parsed_triple.isOSWindows());
        is_x86_64_linux_ =
            (parsed_triple.isArch64Bit() && parsed_triple.isX86() && parsed_triple.isOSLinux());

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
        loops_proved_fn_ids_.reserve(rep.loops_proved_fn_ids.size());
        for (const auto& id : rep.loops_proved_fn_ids) {
            loops_proved_fn_ids_.insert(id);
        }

        compute_call_graph_facts(
            mod_ir_,
            struct_decls_,
            enum_decls_,
            loops_proved_fn_ids_,
            cyclic_fn_ids_,
            calls_extern_fn_ids_,
            reaches_unproved_while_fn_ids_,
            touches_mutex_fn_ids_);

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
        if (!lower_declared_types() || !declare_globals() || !declare_externs() ||
            !declare_functions() || !lower_function_bodies() || !emit_test_thunks()) {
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
                llvm::Type* fty = lower_mem_type(f.type, depth + 1);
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
                llvm::Type* pty = lower_mem_type(*v.payload, depth + 1);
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
            "telos.result." + mangle_type_injective(ok_t) + "_" + mangle_type_injective(err_t);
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

    llvm::StructType* lower_slice_type(const TelosType& elem_t) {
        const std::string key = "telos.slice." + mangle_type_injective(elem_t);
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

    llvm::StructType* lower_mut_slice_type(const TelosType& elem_t) {
        const std::string key = "telos.mut_slice." + mangle_type_injective(elem_t);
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

    llvm::StructType* lower_buf_type(const TelosType& elem_t) {
        const std::string key = "telos.buf." + mangle_type_injective(elem_t);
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

    llvm::StructType* lower_mutex_type(const TelosType& elem_t, uint32_t depth = 0) {
        if (!require_x86_64_linux("Mutex<T>")) {
            return nullptr;
        }
        const std::string key = "telos.mutex." + mangle_type_injective(elem_t);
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

    llvm::StructType* lower_thread_handle_type(const TelosType& ret_t) {
        if (!require_x86_64_linux("ThreadHandle<R>")) {
            return nullptr;
        }
        const std::string key = "telos.thread_handle." + mangle_type_injective(ret_t);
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
    llvm::Type* lower_mem_type(const TelosType& t, uint32_t depth = 0) {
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
            case TypeKind::Mutex:
                if (!t.elem) {
                    set_error("Mutex type missing elem type in LLVM lowering");
                    return nullptr;
                }
                return lower_mutex_type(*t.elem, depth);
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
        }
        set_error("Unsupported TelosType in LLVM lowering: " + type_to_string(t));
        return nullptr;
    }

    // SSA / scalar ABI value type: `bool` is `i1` (`zeroext` across scalar C ABI boundaries).
    llvm::Type* lower_ssa_type(const TelosType& t, uint32_t depth = 0) {
        if (unwrap_own(t).kind == TypeKind::Bool) {
            return llvm::Type::getInt1Ty(ctx_);
        }
        return lower_mem_type(t, depth);
    }

    llvm::Value* to_mem_value(llvm::Value* ssa_val, const TelosType& t) {
        if (unwrap_own(t).kind == TypeKind::Bool && ssa_val->getType()->isIntegerTy(1)) {
            return tag(builder_.CreateZExt(
                ssa_val, llvm::Type::getInt8Ty(ctx_), "bool.to_mem"));
        }
        return ssa_val;
    }

    llvm::Value* from_mem_value(llvm::Value* mem_val, const TelosType& t) {
        if (unwrap_own(t).kind == TypeKind::Bool && mem_val->getType()->isIntegerTy(8)) {
            return tag(builder_.CreateICmpNE(
                mem_val,
                llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0),
                "bool.from_mem"));
        }
        return mem_val;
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

    bool classify_eightbytes(const TelosType& t,
                             uint64_t base_offset,
                             EightbyteInfo eb[2],
                             uint32_t depth = 0) {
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
            case TypeKind::Box: {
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
                    if (!classify_eightbytes(
                            sd.fields[i].type,
                            base_offset + sl->getElementOffset(static_cast<unsigned>(i)),
                            eb,
                            depth + 1)) {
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
            case TypeKind::Mutex:
                set_error("Unsupported type in SysV aggregate classification: " + type_to_string(u));
                return false;
        }
        return false;
    }

    llvm::Type* eightbyte_to_llvm_type(const EightbyteInfo& eb, uint64_t eb_bytes) {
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

    std::optional<FnAbi> compute_fn_abi(const std::vector<ParamDecl>& params,
                                        const TelosType& ret_type,
                                        bool is_c_abi_boundary,
                                        std::string_view fn_name) {
        FnAbi abi;
        const llvm::DataLayout& dl = llvm_mod_->getDataLayout();

        // Fail closed on C ABI boundaries passing/returning Mutex<T> or Atomic<T> by value
        // (Ref<Mutex<T>> / Ref<Atomic<T>> and internal functions remain allowed).
        if (is_c_abi_boundary) {
            auto is_sync_by_value = [](const TelosType& ty) noexcept -> bool {
                const TypeKind k = unwrap_own(ty).kind;
                return k == TypeKind::Mutex || k == TypeKind::Atomic;
            };
            if (is_sync_by_value(ret_type)) {
                set_error("C ABI boundary function '" + std::string(fn_name) +
                          "' cannot return '" + type_to_string(ret_type) + "' by value");
                return std::nullopt;
            }
            for (const auto& p : params) {
                if (is_sync_by_value(p.type)) {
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
            const llvm::Align al = dl.getABITypeAlign(ret_mem_ty);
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
                const llvm::Align al = dl.getABITypeAlign(p_mem_ty);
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

    llvm::Constant* const_to_mem(llvm::Constant* c, const TelosType& t) {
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

    bool serialize_const_bytes(llvm::Constant* c,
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

    llvm::Constant* pack_const_tagged_union(llvm::StructType* union_ty,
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

    ConstTypedVal lower_const_init_ssa(const Expr& expr, uint32_t depth = 0) {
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
                    }
                    set_error("Unsupported unary operation in global constant initializer");
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (!node.lhs || !node.rhs) {
                        set_error("Null binary operand in global constant initializer");
                        return {};
                    }
                    ConstTypedVal lv = lower_const_init_ssa(*node.lhs, depth + 1);
                    ConstTypedVal rv = lower_const_init_ssa(*node.rhs, depth + 1);
                    if (lv.val == nullptr || rv.val == nullptr) {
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
                            return {llvm::ConstantInt::getBool(ctx_, !a.isZero() && !b.isZero()),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Or:
                            return {llvm::ConstantInt::getBool(ctx_, !a.isZero() || !b.isZero()),
                                    TelosType{TypeKind::Bool}};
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
                } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                    auto dit = struct_decls_.find(node.type_name);
                    llvm::StructType* sty = lower_struct_type(node.type_name);
                    if (dit == struct_decls_.end() || sty == nullptr) {
                        set_error("Unknown struct in global constant initializer: " +
                                  node.type_name);
                        return {};
                    }
                    const StructDecl& sd = *dit->second;
                    std::vector<llvm::Constant*> fields;
                    if (sd.fields.empty()) {
                        fields.push_back(llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0));
                    } else {
                        fields.reserve(sd.fields.size());
                        for (size_t i = 0; i < sd.fields.size() && i < node.field_values.size();
                             ++i) {
                            ConstTypedVal fv = lower_const_init_ssa(node.field_values[i], depth + 1);
                            if (fv.val == nullptr) {
                                return {};
                            }
                            fields.push_back(const_to_mem(fv.val, sd.fields[i].type));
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
                } else {
                    set_error("Unsupported expression in global constant initializer");
                    return {};
                }
            },
            expr.node);
    }

    llvm::Constant* lower_const_init(const Expr& expr, const TelosType& expected_type) {
        ConstTypedVal cv = lower_const_init_ssa(expr, 0);
        if (cv.val == nullptr) {
            return nullptr;
        }
        return const_to_mem(cv.val, expected_type);
    }

    bool declare_globals() {
        const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
        for (const auto& g : mod_ir_.globals) {
            if (!g.type.elem) {
                set_error("Global '" + g.name + "' missing element type");
                return false;
            }
            const TelosType& inner_ty = *g.type.elem;
            llvm::Constant* init_mem = lower_const_init(g.init, inner_ty);
            if (init_mem == nullptr) {
                return false;
            }
            const std::string llvm_name = "__telos_global_" + g.name;
            if (g.type.kind == TypeKind::Mutex) {
                llvm::StructType* mty = lower_mutex_type(inner_ty);
                if (mty == nullptr) {
                    return false;
                }
                llvm::Type* mtx_arr_ty = llvm::ArrayType::get(llvm::Type::getInt64Ty(ctx_), 5);
                llvm::Constant* zero_mtx = llvm::ConstantAggregateZero::get(mtx_arr_ty);
                llvm::Constant* gv_init = llvm::ConstantStruct::get(mty, {zero_mtx, init_mem});
                auto* gv = new llvm::GlobalVariable(
                    *llvm_mod_,
                    mty,
                    /*isConstant=*/false,
                    llvm::GlobalValue::InternalLinkage,
                    gv_init,
                    llvm_name);
                const uint64_t align_bytes =
                    std::max<uint64_t>(8u, dl.getABITypeAlign(mty).value());
                gv->setAlignment(llvm::Align(align_bytes));
                global_ptrs_.emplace(g.name, GlobalSlot{gv, mty, g.type});
            } else if (g.type.kind == TypeKind::Atomic) {
                llvm::Type* aty = lower_mem_type(inner_ty);
                if (aty == nullptr) {
                    return false;
                }
                auto* gv = new llvm::GlobalVariable(
                    *llvm_mod_,
                    aty,
                    /*isConstant=*/false,
                    llvm::GlobalValue::InternalLinkage,
                    init_mem,
                    llvm_name);
                const uint64_t sz = std::max<uint64_t>(1u, dl.getTypeAllocSize(aty));
                gv->setAlignment(llvm::Align(sz));
                global_ptrs_.emplace(g.name, GlobalSlot{gv, aty, g.type});
            } else {
                set_error("Global '" + g.name + "' must have Mutex<T> or Atomic<T> type");
                return false;
            }
        }
        return true;
    }

    bool declare_externs() {
        for (const auto& ext : mod_ir_.externs) {
            auto abi_opt =
                compute_fn_abi(ext.params, ext.ret_type, /*is_c_abi_boundary=*/true, ext.c_name);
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
            const bool is_c_boundary = fn_decl.export_c || fn_decl.name == "main";
            auto abi_opt =
                compute_fn_abi(fn_decl.params, fn_decl.ret_type, is_c_boundary, fn_decl.name);
            if (!abi_opt.has_value()) {
                return false;
            }
            const FnAbi& abi = *abi_opt;

            const bool is_external =
                is_c_boundary ||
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
            const bool is_pure_terminating =
                (fn_decl.effects == EffectBits::Pure) &&
                !calls_extern_fn_ids_.contains(fn_decl.id) &&
                !cyclic_fn_ids_.contains(fn_decl.id) &&
                !reaches_unproved_while_fn_ids_.contains(fn_decl.id) &&
                !touches_mutex_fn_ids_.contains(fn_decl.id);

            if (is_pure_terminating) {
                fn->addFnAttr(llvm::Attribute::WillReturn);
                if (abi.ret.kind != AbiKind::SRet) {
                    bool touches_arg_mem = false;
                    bool has_mut_or_drop = false;
                    for (size_t pi = 0; pi < fn_decl.params.size(); ++pi) {
                        if (type_contains_mutable_or_drop(
                                fn_decl.params[pi].type, struct_decls_, enum_decls_)) {
                            has_mut_or_drop = true;
                            break;
                        }
                        if (abi.params[pi].kind == AbiKind::ByVal ||
                            type_contains_pointer(fn_decl.params[pi].type, struct_decls_, enum_decls_)) {
                            touches_arg_mem = true;
                        }
                    }
                    if (!has_mut_or_drop) {
                        if (!touches_arg_mem) {
                            fn->setDoesNotAccessMemory();
                        } else {
                            fn->setOnlyReadsMemory();
                        }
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

    llvm::Function* get_or_declare_malloc() {
        if (auto* existing = llvm_mod_->getFunction("malloc")) {
            return existing;
        }
        auto* fty = llvm::FunctionType::get(
            llvm::PointerType::getUnqual(ctx_), {llvm::Type::getInt64Ty(ctx_)}, /*isVarArg=*/false);
        auto* fn = llvm::Function::Create(
            fty, llvm::Function::ExternalLinkage, "malloc", llvm_mod_.get());
        fn->addFnAttr(llvm::Attribute::NoUnwind);
        fn->addFnAttr("target-cpu", cpu_);
        return fn;
    }

    llvm::Function* get_or_declare_free() {
        if (auto* existing = llvm_mod_->getFunction("free")) {
            return existing;
        }
        auto* fty = llvm::FunctionType::get(
            llvm::Type::getVoidTy(ctx_), {llvm::PointerType::getUnqual(ctx_)}, /*isVarArg=*/false);
        auto* fn = llvm::Function::Create(
            fty, llvm::Function::ExternalLinkage, "free", llvm_mod_.get());
        fn->addFnAttr(llvm::Attribute::NoUnwind);
        fn->addFnAttr("target-cpu", cpu_);
        return fn;
    }

    llvm::Function* get_or_declare_pthread_mutex_op(const char* name) {
        if (auto* existing = llvm_mod_->getFunction(name)) {
            return existing;
        }
        auto* fty = llvm::FunctionType::get(
            llvm::Type::getInt32Ty(ctx_),
            {llvm::PointerType::getUnqual(ctx_)},
            /*isVarArg=*/false);
        auto* fn = llvm::Function::Create(
            fty, llvm::Function::ExternalLinkage, name, llvm_mod_.get());
        fn->addFnAttr(llvm::Attribute::NoUnwind);
        fn->addFnAttr("target-cpu", cpu_);
        return fn;
    }

    llvm::Function* get_or_declare_pthread_create() {
        if (auto* existing = llvm_mod_->getFunction("pthread_create")) {
            return existing;
        }
        llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
        auto* fty = llvm::FunctionType::get(
            llvm::Type::getInt32Ty(ctx_),
            {ptr_ty, ptr_ty, ptr_ty, ptr_ty},
            /*isVarArg=*/false);
        auto* fn = llvm::Function::Create(
            fty, llvm::Function::ExternalLinkage, "pthread_create", llvm_mod_.get());
        fn->addFnAttr(llvm::Attribute::NoUnwind);
        fn->addFnAttr("target-cpu", cpu_);
        return fn;
    }

    llvm::Function* get_or_declare_pthread_join() {
        if (auto* existing = llvm_mod_->getFunction("pthread_join")) {
            return existing;
        }
        auto* fty = llvm::FunctionType::get(
            llvm::Type::getInt32Ty(ctx_),
            {llvm::Type::getInt64Ty(ctx_), llvm::PointerType::getUnqual(ctx_)},
            /*isVarArg=*/false);
        auto* fn = llvm::Function::Create(
            fty, llvm::Function::ExternalLinkage, "pthread_join", llvm_mod_.get());
        fn->addFnAttr(llvm::Attribute::NoUnwind);
        fn->addFnAttr("target-cpu", cpu_);
        return fn;
    }

    bool type_needs_drop(const TelosType& t) const {
        std::unordered_set<std::string> visited;
        return type_needs_drop_impl(t, struct_decls_, enum_decls_, visited);
    }

    llvm::Function* get_or_emit_drop_fn(const TelosType& ty) {
        const TelosType& u = unwrap_own(ty);
        const std::string key = mangle_type_injective(u);
        if (auto it = drop_fns_.find(key); it != drop_fns_.end()) {
            return it->second;
        }
        auto* fty = llvm::FunctionType::get(
            llvm::Type::getVoidTy(ctx_), {llvm::PointerType::getUnqual(ctx_)}, /*isVarArg=*/false);
        auto* fn = llvm::Function::Create(
            fty, llvm::Function::InternalLinkage, "__telos_drop_" + key, llvm_mod_.get());
        fn->addFnAttr(llvm::Attribute::NoUnwind);
        fn->addFnAttr("target-cpu", cpu_);
        drop_fns_.emplace(key, fn);

        llvm::BasicBlock* saved_bb = builder_.GetInsertBlock();
        llvm::BasicBlock::iterator saved_pt = builder_.GetInsertPoint();
        llvm::MDNode* saved_md = current_md_;
        current_md_ = nullptr;

        llvm::BasicBlock* entry = llvm::BasicBlock::Create(ctx_, "entry", fn);
        builder_.SetInsertPoint(entry);
        llvm::Value* arg_ptr = &(*fn->arg_begin());
        arg_ptr->setName("val.ptr");

        emit_drop_value_inline(arg_ptr, u, fn, 0);
        builder_.CreateRetVoid();

        current_md_ = saved_md;
        if (saved_bb != nullptr) {
            builder_.SetInsertPoint(saved_bb, saved_pt);
        }
        return fn;
    }

    void emit_drop_value(llvm::Value* val_ptr,
                         const TelosType& ty,
                         llvm::Function* cur_fn,
                         uint32_t depth = 0) {
        if (depth > kMaxTypeDepth || !type_needs_drop(ty)) {
            return;
        }
        const TelosType& u = unwrap_own(ty);
        if (u.kind == TypeKind::Struct || u.kind == TypeKind::Enum) {
            llvm::Function* drop_fn = get_or_emit_drop_fn(u);
            tag(builder_.CreateCall(drop_fn, {val_ptr}));
            return;
        }
        emit_drop_value_inline(val_ptr, u, cur_fn, depth);
    }

    void emit_drop_value_inline(llvm::Value* val_ptr,
                                const TelosType& u,
                                llvm::Function* cur_fn,
                                uint32_t depth) {
        if (depth > kMaxTypeDepth || !type_needs_drop(u)) {
            return;
        }
        llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
        llvm::IntegerType* i64_ty = llvm::Type::getInt64Ty(ctx_);
        llvm::IntegerType* i32_ty = llvm::Type::getInt32Ty(ctx_);

        switch (u.kind) {
            case TypeKind::Box: {
                llvm::Value* raw_ptr = tag(builder_.CreateLoad(ptr_ty, val_ptr, "drop.box.ptr"));
                llvm::Value* nonnull = tag(builder_.CreateICmpNE(
                    raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "drop.box.nonnull"));
                llvm::BasicBlock* free_bb =
                    llvm::BasicBlock::Create(ctx_, "drop.box.free", cur_fn);
                llvm::BasicBlock* done_bb =
                    llvm::BasicBlock::Create(ctx_, "drop.box.done", cur_fn);
                tag(builder_.CreateCondBr(nonnull, free_bb, done_bb));

                builder_.SetInsertPoint(free_bb);
                if (u.elem && type_needs_drop(*u.elem)) {
                    emit_drop_value(raw_ptr, *u.elem, cur_fn, depth + 1);
                }
                tag(builder_.CreateCall(get_or_declare_free(), {raw_ptr}));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return;
            }
            case TypeKind::Buf: {
                if (!u.elem) {
                    return;
                }
                llvm::StructType* bty = lower_buf_type(*u.elem);
                llvm::Value* data_field =
                    tag(builder_.CreateStructGEP(bty, val_ptr, 0, "drop.buf.data.ptr"));
                llvm::Value* data_ptr =
                    tag(builder_.CreateLoad(ptr_ty, data_field, "drop.buf.data"));
                llvm::Value* nonnull = tag(builder_.CreateICmpNE(
                    data_ptr, llvm::ConstantPointerNull::get(ptr_ty), "drop.buf.nonnull"));
                llvm::BasicBlock* free_bb =
                    llvm::BasicBlock::Create(ctx_, "drop.buf.free", cur_fn);
                llvm::BasicBlock* done_bb =
                    llvm::BasicBlock::Create(ctx_, "drop.buf.done", cur_fn);
                tag(builder_.CreateCondBr(nonnull, free_bb, done_bb));

                builder_.SetInsertPoint(free_bb);
                if (type_needs_drop(*u.elem)) {
                    llvm::Type* elem_mem_ty = lower_mem_type(*u.elem);
                    if (elem_mem_ty != nullptr) {
                        llvm::Value* len_field =
                            tag(builder_.CreateStructGEP(bty, val_ptr, 1, "drop.buf.len.ptr"));
                        llvm::Value* len_val =
                            tag(builder_.CreateLoad(i64_ty, len_field, "drop.buf.len"));
                        llvm::AllocaInst* idx_alloca =
                            create_entry_alloca(cur_fn, i64_ty, "drop.buf.idx");
                        tag(builder_.CreateStore(llvm::ConstantInt::get(i64_ty, 0), idx_alloca));

                        llvm::BasicBlock* loop_cond =
                            llvm::BasicBlock::Create(ctx_, "drop.buf.cond", cur_fn);
                        llvm::BasicBlock* loop_body =
                            llvm::BasicBlock::Create(ctx_, "drop.buf.body", cur_fn);
                        llvm::BasicBlock* loop_end =
                            llvm::BasicBlock::Create(ctx_, "drop.buf.end", cur_fn);
                        tag(builder_.CreateBr(loop_cond));

                        builder_.SetInsertPoint(loop_cond);
                        llvm::Value* cur_i =
                            tag(builder_.CreateLoad(i64_ty, idx_alloca, "drop.buf.i"));
                        llvm::Value* cmp =
                            tag(builder_.CreateICmpSLT(cur_i, len_val, "drop.buf.cmp"));
                        tag(builder_.CreateCondBr(cmp, loop_body, loop_end));

                        builder_.SetInsertPoint(loop_body);
                        llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                            elem_mem_ty, data_ptr, cur_i, "drop.buf.elem.ptr"));
                        emit_drop_value(elem_ptr, *u.elem, cur_fn, depth + 1);
                        llvm::Value* next_i = tag(builder_.CreateAdd(
                            cur_i, llvm::ConstantInt::get(i64_ty, 1), "drop.buf.next"));
                        tag(builder_.CreateStore(next_i, idx_alloca));
                        tag(builder_.CreateBr(loop_cond));

                        builder_.SetInsertPoint(loop_end);
                    }
                }
                tag(builder_.CreateCall(get_or_declare_free(), {data_ptr}));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return;
            }
            case TypeKind::Struct: {
                auto dit = struct_decls_.find(u.name);
                llvm::StructType* sty = lower_struct_type(u.name);
                if (dit == struct_decls_.end() || sty == nullptr) {
                    return;
                }
                const auto& fields = dit->second->fields;
                for (size_t i = fields.size(); i-- > 0;) {
                    if (type_needs_drop(fields[i].type)) {
                        llvm::Value* fptr = tag(builder_.CreateStructGEP(
                            sty, val_ptr, static_cast<unsigned>(i),
                            "drop.field." + fields[i].name));
                        emit_drop_value(fptr, fields[i].type, cur_fn, depth + 1);
                    }
                }
                return;
            }
            case TypeKind::Enum: {
                auto dit = enum_decls_.find(u.name);
                llvm::StructType* ety = lower_enum_type(u.name);
                if (dit == enum_decls_.end() || ety == nullptr || ety->getNumElements() <= 1) {
                    return;
                }
                const auto& variants = dit->second->variants;
                std::vector<size_t> droppable;
                for (size_t i = 0; i < variants.size(); ++i) {
                    if (variants[i].payload.has_value() && type_needs_drop(*variants[i].payload)) {
                        droppable.push_back(i);
                    }
                }
                if (droppable.empty()) {
                    return;
                }
                llvm::Value* tag_ptr =
                    tag(builder_.CreateStructGEP(ety, val_ptr, 0, "drop.enum.tag.ptr"));
                llvm::Value* tag_val = tag(builder_.CreateLoad(i32_ty, tag_ptr, "drop.enum.tag"));
                llvm::BasicBlock* done_bb =
                    llvm::BasicBlock::Create(ctx_, "drop.enum.done", cur_fn);
                llvm::SwitchInst* sw = tag(builder_.CreateSwitch(
                    tag_val, done_bb, static_cast<unsigned>(droppable.size())));
                for (size_t vi : droppable) {
                    llvm::BasicBlock* arm_bb = llvm::BasicBlock::Create(
                        ctx_, "drop.enum." + variants[vi].name, cur_fn);
                    sw->addCase(
                        llvm::ConstantInt::getSigned(i32_ty, static_cast<int32_t>(vi)), arm_bb);
                    builder_.SetInsertPoint(arm_bb);
                    llvm::Value* payload_ptr =
                        tag(builder_.CreateStructGEP(ety, val_ptr, 1, "drop.enum.payload"));
                    emit_drop_value(payload_ptr, *variants[vi].payload, cur_fn, depth + 1);
                    tag(builder_.CreateBr(done_bb));
                }
                builder_.SetInsertPoint(done_bb);
                return;
            }
            case TypeKind::Result: {
                if (!u.elem || !u.err_type) {
                    return;
                }
                const bool ok_drop = type_needs_drop(*u.elem);
                const bool err_drop = type_needs_drop(*u.err_type);
                if (!ok_drop && !err_drop) {
                    return;
                }
                llvm::StructType* rty = lower_result_type(*u.elem, *u.err_type);
                if (rty == nullptr || rty->getNumElements() <= 1) {
                    return;
                }
                llvm::Value* tag_ptr =
                    tag(builder_.CreateStructGEP(rty, val_ptr, 0, "drop.res.tag.ptr"));
                llvm::Value* tag_val = tag(builder_.CreateLoad(i32_ty, tag_ptr, "drop.res.tag"));
                llvm::BasicBlock* done_bb =
                    llvm::BasicBlock::Create(ctx_, "drop.res.done", cur_fn);
                llvm::SwitchInst* sw = tag(builder_.CreateSwitch(
                    tag_val, done_bb, (ok_drop ? 1u : 0u) + (err_drop ? 1u : 0u)));
                if (ok_drop) {
                    llvm::BasicBlock* ok_bb =
                        llvm::BasicBlock::Create(ctx_, "drop.res.ok", cur_fn);
                    sw->addCase(llvm::ConstantInt::getSigned(i32_ty, 0), ok_bb);
                    builder_.SetInsertPoint(ok_bb);
                    llvm::Value* payload_ptr =
                        tag(builder_.CreateStructGEP(rty, val_ptr, 1, "drop.res.ok.payload"));
                    emit_drop_value(payload_ptr, *u.elem, cur_fn, depth + 1);
                    tag(builder_.CreateBr(done_bb));
                }
                if (err_drop) {
                    llvm::BasicBlock* err_bb =
                        llvm::BasicBlock::Create(ctx_, "drop.res.err", cur_fn);
                    sw->addCase(llvm::ConstantInt::getSigned(i32_ty, 1), err_bb);
                    builder_.SetInsertPoint(err_bb);
                    llvm::Value* payload_ptr =
                        tag(builder_.CreateStructGEP(rty, val_ptr, 1, "drop.res.err.payload"));
                    emit_drop_value(payload_ptr, *u.err_type, cur_fn, depth + 1);
                    tag(builder_.CreateBr(done_bb));
                }
                builder_.SetInsertPoint(done_bb);
                return;
            }
            case TypeKind::Mutex: {
                if (!u.elem || !require_x86_64_linux("Mutex<T> drop")) {
                    return;
                }
                llvm::StructType* mty = lower_mutex_type(*u.elem);
                if (mty == nullptr) {
                    return;
                }
                if (type_needs_drop(*u.elem)) {
                    llvm::Value* payload_ptr =
                        tag(builder_.CreateStructGEP(mty, val_ptr, 1, "drop.mutex.payload"));
                    emit_drop_value(payload_ptr, *u.elem, cur_fn, depth + 1);
                }
                tag(builder_.CreateCall(
                    get_or_declare_pthread_mutex_op("pthread_mutex_destroy"), {val_ptr}));
                return;
            }
            default:
                return;
        }
    }

    void emit_drop_slot_ptr(llvm::AllocaInst* val_alloca,
                            llvm::AllocaInst* live_flag,
                            const TelosType& ty,
                            llvm::Function* cur_fn,
                            const std::string& label) {
        if (val_alloca == nullptr || live_flag == nullptr || !type_needs_drop(ty)) {
            return;
        }
        llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
        llvm::Value* flag_val =
            tag(builder_.CreateLoad(i8_ty, live_flag, label + ".live"));
        llvm::Value* is_live = tag(builder_.CreateICmpNE(
            flag_val, llvm::ConstantInt::get(i8_ty, 0), label + ".is_live"));
        llvm::BasicBlock* drop_bb =
            llvm::BasicBlock::Create(ctx_, "drop." + label, cur_fn);
        llvm::BasicBlock* skip_bb =
            llvm::BasicBlock::Create(ctx_, "drop." + label + ".done", cur_fn);
        tag(builder_.CreateCondBr(is_live, drop_bb, skip_bb));

        builder_.SetInsertPoint(drop_bb);
        tag(builder_.CreateStore(llvm::ConstantInt::get(i8_ty, 0), live_flag));
        emit_drop_value(val_alloca, ty, cur_fn, 0);
        tag(builder_.CreateBr(skip_bb));

        builder_.SetInsertPoint(skip_bb);
    }

    void emit_scope_drops(size_t target_depth, llvm::Function* cur_fn, bool pop_slots) {
        const bool can_emit = (builder_.GetInsertBlock() != nullptr &&
                               builder_.GetInsertBlock()->getTerminator() == nullptr);
        for (size_t i = drop_stack_.size(); i-- > 0;) {
            if (drop_stack_[i].scope_depth < target_depth) {
                break;
            }
            if (can_emit) {
                emit_drop_slot_ptr(drop_stack_[i].val_alloca,
                                   drop_stack_[i].live_flag,
                                   drop_stack_[i].type,
                                   cur_fn,
                                   drop_stack_[i].var_name);
            }
        }
        if (pop_slots) {
            while (!drop_stack_.empty() && drop_stack_.back().scope_depth >= target_depth) {
                drop_stack_.pop_back();
            }
        }
    }

    // Emits LIFO cleanup across all enclosing scopes on Stmt::Return without popping stacks.
    // At each scope depth `d` from innermost to outermost:
    //   1. Drop local DropSlots at depth `d` (inner locals inside a WithLock),
    //   2. Unlock ActiveUnlocks at depth `d` BEFORE dropping outer locals (including local Mutex<T>)
    //      at depths `< d` so pthread_mutex_destroy is NEVER called on a still-locked mutex.
    void emit_return_cleanup(llvm::Function* cur_fn, size_t num_scopes) {
        const bool can_emit = (builder_.GetInsertBlock() != nullptr &&
                               builder_.GetInsertBlock()->getTerminator() == nullptr);
        if (!can_emit) {
            return;
        }
        for (size_t d = num_scopes; d-- > 0;) {
            for (size_t i = drop_stack_.size(); i-- > 0;) {
                if (drop_stack_[i].scope_depth == d) {
                    emit_drop_slot_ptr(drop_stack_[i].val_alloca,
                                       drop_stack_[i].live_flag,
                                       drop_stack_[i].type,
                                       cur_fn,
                                       drop_stack_[i].var_name);
                }
            }
            for (size_t i = active_unlocks_.size(); i-- > 0;) {
                if (active_unlocks_[i].scope_depth == d) {
                    tag(builder_.CreateCall(
                        get_or_declare_pthread_mutex_op("pthread_mutex_unlock"),
                        {active_unlocks_[i].mtx_ptr}));
                }
            }
            for (size_t i = temp_drops_.size(); i-- > 0;) {
                if (temp_drops_[i].scope_depth == d) {
                    emit_drop_slot_ptr(temp_drops_[i].val_alloca,
                                       temp_drops_[i].live_flag,
                                       temp_drops_[i].type,
                                       cur_fn,
                                       "ret.tmp." + std::to_string(i));
                }
            }
        }
    }

    llvm::AllocaInst* register_drop_slot(const std::string& var_name,
                                         const TelosType& ty,
                                         llvm::AllocaInst* val_alloca,
                                         llvm::Function* cur_fn,
                                         size_t scope_depth,
                                         bool initially_live) {
        if (!type_needs_drop(ty)) {
            return nullptr;
        }
        llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
        llvm::AllocaInst* flag = create_entry_alloca(cur_fn, i8_ty, var_name + ".live");
        tag(builder_.CreateStore(llvm::ConstantInt::get(i8_ty, initially_live ? 1 : 0), flag));
        drop_stack_.push_back(DropSlot{var_name, ty, val_alloca, flag, scope_depth});
        return flag;
    }

    // Allocates an entry-block i8 flag initialized to 0 in the entry block so conditional
    // evaluation (e.g., short-circuit && / || RHS) never leaves an uninitialized live flag.
    llvm::AllocaInst* create_entry_zeroed_flag(llvm::Function* fn, const std::string& name) {
        llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
        llvm::IRBuilder<> tmp_builder(&fn->getEntryBlock(), fn->getEntryBlock().begin());
        llvm::AllocaInst* flag = tmp_builder.CreateAlloca(i8_ty, nullptr, name);
        tmp_builder.CreateStore(llvm::ConstantInt::get(i8_ty, 0), flag);
        return tag(flag);
    }

    // Registers an owned droppable rvalue on the statement-level temporary drop stack when
    // `!allow_move` (so it remains addressable for FieldGet/Deref/SliceIndex/BufLen and is
    // deterministically dropped at statement end unless partially moved out).
    TypedValue finalize_rvalue(llvm::Value* val,
                               TelosType ty,
                               llvm::Function* cur_fn,
                               bool allow_move,
                               const char* label,
                               size_t scope_depth) {
        if (allow_move || !type_needs_drop(ty)) {
            return TypedValue{val, std::move(ty)};
        }
        llvm::Type* mem_ty = lower_mem_type(ty);
        if (mem_ty == nullptr) {
            return {};
        }
        llvm::AllocaInst* tmp_alloca =
            create_entry_alloca(cur_fn, mem_ty, std::string(label) + ".tmp");
        llvm::AllocaInst* tmp_flag =
            create_entry_zeroed_flag(cur_fn, std::string(label) + ".tmp.live");
        tag(builder_.CreateStore(to_mem_value(val, ty), tmp_alloca));
        tag(builder_.CreateStore(
            llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 1), tmp_flag));
        temp_drops_.push_back(TempDropSlot{ty, tmp_alloca, tmp_flag, scope_depth});
        TypedValue tv;
        tv.val = val;
        tv.type = ty;
        tv.owner_alloca = tmp_alloca;
        tv.owner_live_flag = tmp_flag;
        tv.owner_type = std::move(ty);
        tv.place_ptr = tmp_alloca;
        tv.is_projected = false;
        tv.rooted_in_borrow = false;
        return tv;
    }

    void flush_temp_drops(size_t mark, llvm::Function* cur_fn) {
        const bool can_emit = (builder_.GetInsertBlock() != nullptr &&
                               builder_.GetInsertBlock()->getTerminator() == nullptr);
        for (size_t i = temp_drops_.size(); i > mark; --i) {
            const auto& slot = temp_drops_[i - 1];
            if (can_emit) {
                emit_drop_slot_ptr(slot.val_alloca,
                                   slot.live_flag,
                                   slot.type,
                                   cur_fn,
                                   "tmp." + std::to_string(i - 1));
            }
        }
        temp_drops_.resize(mark);
    }

    // Completes a partial move of a droppable leaf (`leaf_place_ptr` of `leaf_type`) out of an
    // owned root (`owner_alloca` / `owner_live_flag` / `owner_type`):
    // 1. Zeroes the moved-out leaf slot in place (all-zero Box/Buf/Struct/Enum/Result is a no-op
    //    in `emit_drop_value`),
    // 2. Drops the remaining root storage (freeing all sibling fields and outer Box shells),
    // 3. Clears `owner_live_flag = 0`.
    void emit_partial_move_cleanup(llvm::Value* leaf_place_ptr,
                                   llvm::Type* leaf_mem_ty,
                                   llvm::AllocaInst* owner_alloca,
                                   llvm::AllocaInst* owner_live_flag,
                                   const TelosType& owner_type,
                                   llvm::Function* cur_fn) {
        if (leaf_place_ptr != nullptr && leaf_mem_ty != nullptr) {
            tag(builder_.CreateStore(llvm::Constant::getNullValue(leaf_mem_ty), leaf_place_ptr));
        }
        if (owner_live_flag != nullptr) {
            tag(builder_.CreateStore(
                llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0), owner_live_flag));
        }
        if (owner_alloca != nullptr && type_needs_drop(owner_type)) {
            emit_drop_value(owner_alloca, owner_type, cur_fn, 0);
        }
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

    llvm::Value* load_slice_or_buf_value(const TypedValue& sv,
                                         const TelosType*& elem_out,
                                         const char* op_name) {
        const TelosType* cur = &sv.type;
        bool is_ref = false;
        while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::Ref ||
                cur->kind == TypeKind::MutRef) &&
               cur->elem) {
            if (cur->kind == TypeKind::Ref || cur->kind == TypeKind::MutRef) {
                is_ref = true;
            }
            cur = cur->elem.get();
        }
        if ((cur->kind != TypeKind::Slice && cur->kind != TypeKind::MutSlice &&
             cur->kind != TypeKind::Buf) ||
            !cur->elem) {
            set_error(std::string(op_name) + " on non-slice/buf type: " + type_to_string(sv.type));
            return nullptr;
        }
        elem_out = cur->elem.get();
        if (is_ref) {
            llvm::StructType* bty = lower_buf_type(*elem_out);
            return tag(builder_.CreateLoad(bty, sv.val, "buf.ref.load"));
        }
        return sv.val;
    }

    static bool is_addressable_place_expr(const Expr& e, uint32_t depth = 0) noexcept {
        if (depth > kMaxIrDepth) {
            return false;
        }
        if (std::holds_alternative<Expr::Var>(e.node) ||
            std::holds_alternative<Expr::Borrow>(e.node) ||
            std::holds_alternative<Expr::BorrowMut>(e.node) ||
            std::holds_alternative<Expr::SliceIndex>(e.node)) {
            return true;
        }
        if (const auto* fg = std::get_if<Expr::FieldGet>(&e.node)) {
            return fg->base != nullptr && is_addressable_place_expr(*fg->base, depth + 1);
        }
        if (const auto* dr = std::get_if<Expr::Deref>(&e.node)) {
            return dr->operand != nullptr && is_addressable_place_expr(*dr->operand, depth + 1);
        }
        return false;
    }

    PlacePtr lower_place_ptr(const Expr& expr,
                             llvm::Function* cur_fn,
                             const ScopeStack& scopes,
                             uint32_t depth) {
        if (depth > kMaxIrDepth) {
            set_error("Place expression nesting depth exceeds kMaxIrDepth");
            return {};
        }
        llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
        if (const auto* v = std::get_if<Expr::Var>(&expr.node)) {
            if (const VarSlot* slot = lookup_var(scopes, v->name)) {
                const bool is_ref = (slot->telos_type.kind == TypeKind::Ref ||
                                     slot->telos_type.kind == TypeKind::MutRef);
                return PlacePtr{
                    slot->alloca,
                    slot->telos_type,
                    is_ref ? nullptr : slot->alloca,
                    is_ref ? nullptr : slot->live_flag,
                    is_ref ? TelosType{} : slot->telos_type,
                    is_ref};
            }
            if (auto git = global_ptrs_.find(v->name); git != global_ptrs_.end()) {
                return PlacePtr{
                    git->second.gv,
                    git->second.telos_type,
                    nullptr,
                    nullptr,
                    TelosType{},
                    /*rooted_in_borrow=*/true};
            }
            set_error("Undeclared variable in place expression: " + v->name);
            return {};
        }
        if (const auto* b = std::get_if<Expr::Borrow>(&expr.node)) {
            if (const VarSlot* slot = lookup_var(scopes, b->var_name)) {
                return PlacePtr{
                    slot->alloca, slot->telos_type, nullptr, nullptr, TelosType{}, true};
            }
            if (auto git = global_ptrs_.find(b->var_name); git != global_ptrs_.end()) {
                return PlacePtr{
                    git->second.gv, git->second.telos_type, nullptr, nullptr, TelosType{}, true};
            }
            set_error("Undeclared variable in borrow place expression: " + b->var_name);
            return {};
        }
        if (const auto* bm = std::get_if<Expr::BorrowMut>(&expr.node)) {
            if (const VarSlot* slot = lookup_var(scopes, bm->var_name)) {
                return PlacePtr{
                    slot->alloca, slot->telos_type, nullptr, nullptr, TelosType{}, true};
            }
            if (auto git = global_ptrs_.find(bm->var_name); git != global_ptrs_.end()) {
                return PlacePtr{
                    git->second.gv, git->second.telos_type, nullptr, nullptr, TelosType{}, true};
            }
            set_error("Undeclared variable in mut_borrow place expression: " + bm->var_name);
            return {};
        }
        if (const auto* fg = std::get_if<Expr::FieldGet>(&expr.node)) {
            if (!fg->base) {
                set_error("Null base in FieldGet place expression");
                return {};
            }
            PlacePtr bp = lower_place_ptr(*fg->base, cur_fn, scopes, depth + 1);
            if (bp.ptr == nullptr) {
                return {};
            }
            while ((bp.pointee_type.kind == TypeKind::Own ||
                    bp.pointee_type.kind == TypeKind::Ref ||
                    bp.pointee_type.kind == TypeKind::MutRef ||
                    bp.pointee_type.kind == TypeKind::Box) &&
                   bp.pointee_type.elem) {
                if (bp.pointee_type.kind == TypeKind::Ref ||
                    bp.pointee_type.kind == TypeKind::MutRef) {
                    bp.rooted_in_borrow = true;
                    bp.owner_alloca = nullptr;
                    bp.owner_live_flag = nullptr;
                    bp.owner_type = TelosType{};
                }
                if (bp.pointee_type.kind != TypeKind::Own) {
                    bp.ptr = tag(builder_.CreateLoad(ptr_ty, bp.ptr, "place.deref"));
                }
                bp.pointee_type = *bp.pointee_type.elem;
            }
            if (bp.pointee_type.kind != TypeKind::Struct) {
                set_error("FieldGet place expression on non-struct type: " +
                          type_to_string(bp.pointee_type));
                return {};
            }
            unsigned f_idx = 0;
            TelosType f_type{};
            if (!find_struct_field(bp.pointee_type.name, fg->field_name, f_idx, f_type)) {
                return {};
            }
            llvm::StructType* sty = lower_struct_type(bp.pointee_type.name);
            if (sty == nullptr) {
                return {};
            }
            llvm::Value* fptr = tag(builder_.CreateStructGEP(
                sty, bp.ptr, f_idx, "place." + fg->field_name + ".ptr"));
            return PlacePtr{
                fptr,
                std::move(f_type),
                bp.owner_alloca,
                bp.owner_live_flag,
                std::move(bp.owner_type),
                bp.rooted_in_borrow};
        }
        if (const auto* dr = std::get_if<Expr::Deref>(&expr.node)) {
            if (!dr->operand) {
                set_error("Null operand in Deref place expression");
                return {};
            }
            PlacePtr op = lower_place_ptr(*dr->operand, cur_fn, scopes, depth + 1);
            if (op.ptr == nullptr) {
                return {};
            }
            while (op.pointee_type.kind == TypeKind::Own && op.pointee_type.elem) {
                op.pointee_type = *op.pointee_type.elem;
            }
            if ((op.pointee_type.kind != TypeKind::Ref &&
                 op.pointee_type.kind != TypeKind::MutRef &&
                 op.pointee_type.kind != TypeKind::Box) ||
                !op.pointee_type.elem) {
                set_error("Deref place expression on non-pointer type: " +
                          type_to_string(op.pointee_type));
                return {};
            }
            if (op.pointee_type.kind == TypeKind::Ref ||
                op.pointee_type.kind == TypeKind::MutRef) {
                op.rooted_in_borrow = true;
                op.owner_alloca = nullptr;
                op.owner_live_flag = nullptr;
                op.owner_type = TelosType{};
            }
            llvm::Value* target = tag(builder_.CreateLoad(ptr_ty, op.ptr, "place.deref"));
            return PlacePtr{
                target,
                *op.pointee_type.elem,
                op.owner_alloca,
                op.owner_live_flag,
                std::move(op.owner_type),
                op.rooted_in_borrow};
        }
        if (const auto* si = std::get_if<Expr::SliceIndex>(&expr.node)) {
            if (!si->slice || !si->index) {
                set_error("Null operand in SliceIndex place expression");
                return {};
            }
            TypedValue sv =
                lower_expr(*si->slice, cur_fn, scopes, depth + 1, /*allow_move=*/false);
            if (sv.val == nullptr) {
                return {};
            }
            TypedValue iv =
                lower_expr(*si->index, cur_fn, scopes, depth + 1, /*allow_move=*/true);
            if (iv.val == nullptr) {
                return {};
            }
            const TelosType* elem_ty = nullptr;
            llvm::Value* sb_val = load_slice_or_buf_value(sv, elem_ty, "SliceIndex");
            if (sb_val == nullptr || elem_ty == nullptr) {
                return {};
            }
            llvm::Type* elem_mem_ty = lower_mem_type(*elem_ty);
            if (elem_mem_ty == nullptr) {
                return {};
            }
            llvm::Value* data_ptr =
                tag(builder_.CreateExtractValue(sb_val, {0}, "place.slice.data"));
            llvm::Value* idx64 = iv.val;
            if (unwrap_own(iv.type).kind == TypeKind::I32) {
                idx64 = tag(builder_.CreateSExt(
                    iv.val, llvm::Type::getInt64Ty(ctx_), "place.idx.sext"));
            }
            // Address-only GEP: NEVER emits a non-atomic load of the element!
            llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                elem_mem_ty, data_ptr, idx64, "place.slice.elem.ptr"));
            return PlacePtr{
                elem_ptr, *elem_ty, nullptr, nullptr, TelosType{}, /*rooted_in_borrow=*/true};
        }
        // Fallback for rvalue expressions: check `tv.place_ptr` FIRST so temp-backed rvalues
        // (such as Box<T> materialized by finalize_rvalue) preserve `pointee_type == typeof(expr)`.
        TypedValue tv = lower_expr(expr, cur_fn, scopes, depth + 1, /*allow_move=*/false);
        if (tv.val == nullptr) {
            return {};
        }
        if (tv.place_ptr != nullptr) {
            return PlacePtr{
                tv.place_ptr,
                tv.type,
                tv.owner_alloca,
                tv.owner_live_flag,
                tv.owner_type,
                tv.rooted_in_borrow};
        }
        const TelosType& u = unwrap_own(tv.type);
        if ((u.kind == TypeKind::Ref || u.kind == TypeKind::MutRef) && u.elem) {
            return PlacePtr{tv.val, *u.elem, nullptr, nullptr, TelosType{}, true};
        }
        set_error("Expression does not produce an addressable place: " + type_to_string(tv.type));
        return {};
    }

    SyncTarget lower_sync_target_ptr(const Expr& expr,
                                     TypeKind expected_kind,
                                     const char* op_name,
                                     llvm::Function* cur_fn,
                                     const ScopeStack& scopes,
                                     uint32_t depth) {
        PlacePtr p = lower_place_ptr(expr, cur_fn, scopes, depth);
        if (p.ptr == nullptr) {
            return {};
        }
        llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
        while ((p.pointee_type.kind == TypeKind::Own ||
                p.pointee_type.kind == TypeKind::Ref ||
                p.pointee_type.kind == TypeKind::MutRef ||
                p.pointee_type.kind == TypeKind::Box) &&
               p.pointee_type.elem) {
            if (p.pointee_type.kind != TypeKind::Own) {
                p.ptr = tag(builder_.CreateLoad(ptr_ty, p.ptr, "sync.deref"));
            }
            p.pointee_type = *p.pointee_type.elem;
        }
        if (p.pointee_type.kind != expected_kind || !p.pointee_type.elem) {
            set_error(std::string(op_name) + " target has unexpected type: " +
                      type_to_string(p.pointee_type));
            return {};
        }
        return SyncTarget{p.ptr, *p.pointee_type.elem};
    }

    SyncTarget lower_mutex_ptr(const Expr& expr,
                               llvm::Function* cur_fn,
                               const ScopeStack& scopes,
                               uint32_t depth) {
        return lower_sync_target_ptr(expr, TypeKind::Mutex, "WithLock", cur_fn, scopes, depth);
    }

    SyncTarget lower_atomic_ptr(const Expr& expr,
                                llvm::Function* cur_fn,
                                const ScopeStack& scopes,
                                uint32_t depth) {
        return lower_sync_target_ptr(expr, TypeKind::Atomic, "Atomic", cur_fn, scopes, depth);
    }

    TypedValue lower_expr(const Expr& expr,
                          llvm::Function* cur_fn,
                          const ScopeStack& scopes,
                          uint32_t depth,
                          bool allow_move = true) {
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
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    const VarSlot* slot = lookup_var(scopes, node.name);
                    if (slot == nullptr) {
                        if (global_ptrs_.contains(node.name)) {
                            set_error("Cannot load GlobalDecl '" + node.name +
                                      "' by value; use with_lock, atomic ops, or borrow");
                            return {};
                        }
                        set_error("Undeclared variable during LLVM lowering: " + node.name);
                        return {};
                    }
                    llvm::Value* loaded =
                        tag(builder_.CreateLoad(slot->llvm_type, slot->alloca, node.name));
                    const bool is_ref = (slot->telos_type.kind == TypeKind::Ref ||
                                         slot->telos_type.kind == TypeKind::MutRef);
                    if (allow_move && slot->live_flag != nullptr) {
                        tag(builder_.CreateStore(
                            llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 0),
                            slot->live_flag));
                        return TypedValue{
                            from_mem_value(loaded, slot->telos_type), slot->telos_type};
                    }
                    TypedValue tv;
                    tv.val = from_mem_value(loaded, slot->telos_type);
                    tv.type = slot->telos_type;
                    tv.owner_alloca = is_ref ? nullptr : slot->alloca;
                    tv.owner_live_flag = is_ref ? nullptr : slot->live_flag;
                    tv.owner_type = is_ref ? TelosType{} : slot->telos_type;
                    tv.place_ptr = slot->alloca;
                    tv.is_projected = false;
                    tv.rooted_in_borrow = is_ref;
                    return tv;
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) {
                        set_error("Null unary operand during LLVM lowering");
                        return {};
                    }
                    TypedValue operand =
                        lower_expr(*node.operand, cur_fn, scopes, depth + 1, allow_move);
                    if (operand.val == nullptr) {
                        return {};
                    }
                    const TypeKind op_k = unwrap_own(operand.type).kind;
                    switch (node.op) {
                        case UnaryOp::Neg:
                            if (is_float_kind(op_k)) {
                                return {tag(builder_.CreateFNeg(operand.val, "fneg")),
                                        std::move(operand.type)};
                            }
                            if (cur_fn_overflow_proved_ && is_signed_int_kind(op_k)) {
                                return {tag(builder_.CreateNSWNeg(operand.val, "neg")),
                                        std::move(operand.type)};
                            }
                            return {tag(builder_.CreateNeg(operand.val, "neg")),
                                    std::move(operand.type)};
                        case UnaryOp::Not:
                            return {tag(builder_.CreateNot(operand.val, "lnot")),
                                    TelosType{TypeKind::Bool}};
                        case UnaryOp::BitNot:
                            return {tag(builder_.CreateNot(operand.val, "bnot")),
                                    std::move(operand.type)};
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
                        TypedValue lhs =
                            lower_expr(*node.lhs, cur_fn, scopes, depth + 1, allow_move);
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
                        TypedValue rhs =
                            lower_expr(*node.rhs, cur_fn, scopes, depth + 1, allow_move);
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

                    TypedValue lhs = lower_expr(*node.lhs, cur_fn, scopes, depth + 1, allow_move);
                    if (lhs.val == nullptr) {
                        return {};
                    }
                    TypedValue rhs = lower_expr(*node.rhs, cur_fn, scopes, depth + 1, allow_move);
                    if (rhs.val == nullptr) {
                        return {};
                    }

                    const TypeKind lk = unwrap_own(lhs.type).kind;
                    const bool is_fp = is_float_kind(lk);
                    const bool is_u = is_unsigned_int_kind(lk);
                    const bool is_s = is_signed_int_kind(lk);

                    switch (node.op) {
                        case BinaryOp::Add:
                            if (is_fp) {
                                return {tag(builder_.CreateFAdd(lhs.val, rhs.val, "fadd")),
                                        std::move(lhs.type)};
                            }
                            if (cur_fn_overflow_proved_ && is_s) {
                                return {tag(builder_.CreateNSWAdd(lhs.val, rhs.val, "add")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateAdd(lhs.val, rhs.val, "add")),
                                    std::move(lhs.type)};
                        case BinaryOp::Sub:
                            if (is_fp) {
                                return {tag(builder_.CreateFSub(lhs.val, rhs.val, "fsub")),
                                        std::move(lhs.type)};
                            }
                            if (cur_fn_overflow_proved_ && is_s) {
                                return {tag(builder_.CreateNSWSub(lhs.val, rhs.val, "sub")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateSub(lhs.val, rhs.val, "sub")),
                                    std::move(lhs.type)};
                        case BinaryOp::Mul:
                            if (is_fp) {
                                return {tag(builder_.CreateFMul(lhs.val, rhs.val, "fmul")),
                                        std::move(lhs.type)};
                            }
                            if (cur_fn_overflow_proved_ && is_s) {
                                return {tag(builder_.CreateNSWMul(lhs.val, rhs.val, "mul")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateMul(lhs.val, rhs.val, "mul")),
                                    std::move(lhs.type)};
                        case BinaryOp::Div:
                            if (is_fp) {
                                return {tag(builder_.CreateFDiv(lhs.val, rhs.val, "fdiv")),
                                        std::move(lhs.type)};
                            }
                            if (is_u) {
                                return {tag(builder_.CreateUDiv(lhs.val, rhs.val, "udiv")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateSDiv(lhs.val, rhs.val, "sdiv")),
                                    std::move(lhs.type)};
                        case BinaryOp::Rem:
                            if (is_u) {
                                return {tag(builder_.CreateURem(lhs.val, rhs.val, "urem")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateSRem(lhs.val, rhs.val, "srem")),
                                    std::move(lhs.type)};
                        case BinaryOp::BitAnd:
                            return {tag(builder_.CreateAnd(lhs.val, rhs.val, "and")),
                                    std::move(lhs.type)};
                        case BinaryOp::BitOr:
                            return {tag(builder_.CreateOr(lhs.val, rhs.val, "or")),
                                    std::move(lhs.type)};
                        case BinaryOp::BitXor:
                            return {tag(builder_.CreateXor(lhs.val, rhs.val, "xor")),
                                    std::move(lhs.type)};
                        case BinaryOp::Shl:
                            return {tag(builder_.CreateShl(lhs.val, rhs.val, "shl")),
                                    std::move(lhs.type)};
                        case BinaryOp::Shr:
                            if (is_u) {
                                return {tag(builder_.CreateLShr(lhs.val, rhs.val, "lshr")),
                                        std::move(lhs.type)};
                            }
                            return {tag(builder_.CreateAShr(lhs.val, rhs.val, "ashr")),
                                    std::move(lhs.type)};
                        case BinaryOp::Eq:
                            if (is_fp) {
                                return {tag(builder_.CreateFCmpOEQ(lhs.val, rhs.val, "feq")),
                                        TelosType{TypeKind::Bool}};
                            }
                            return {tag(builder_.CreateICmpEQ(lhs.val, rhs.val, "eq")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Neq:
                            if (is_fp) {
                                // IEEE-754 / C11 / Z3: NaN != NaN is true -> unordered-or-not-equal!
                                return {tag(builder_.CreateFCmpUNE(lhs.val, rhs.val, "fne")),
                                        TelosType{TypeKind::Bool}};
                            }
                            return {tag(builder_.CreateICmpNE(lhs.val, rhs.val, "ne")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Lt:
                            if (is_fp) {
                                return {tag(builder_.CreateFCmpOLT(lhs.val, rhs.val, "flt")),
                                        TelosType{TypeKind::Bool}};
                            }
                            if (is_u) {
                                return {tag(builder_.CreateICmpULT(lhs.val, rhs.val, "ult")),
                                        TelosType{TypeKind::Bool}};
                            }
                            return {tag(builder_.CreateICmpSLT(lhs.val, rhs.val, "slt")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Lte:
                            if (is_fp) {
                                return {tag(builder_.CreateFCmpOLE(lhs.val, rhs.val, "fle")),
                                        TelosType{TypeKind::Bool}};
                            }
                            if (is_u) {
                                return {tag(builder_.CreateICmpULE(lhs.val, rhs.val, "ule")),
                                        TelosType{TypeKind::Bool}};
                            }
                            return {tag(builder_.CreateICmpSLE(lhs.val, rhs.val, "sle")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Gt:
                            if (is_fp) {
                                return {tag(builder_.CreateFCmpOGT(lhs.val, rhs.val, "fgt")),
                                        TelosType{TypeKind::Bool}};
                            }
                            if (is_u) {
                                return {tag(builder_.CreateICmpUGT(lhs.val, rhs.val, "ugt")),
                                        TelosType{TypeKind::Bool}};
                            }
                            return {tag(builder_.CreateICmpSGT(lhs.val, rhs.val, "sgt")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::Gte:
                            if (is_fp) {
                                return {tag(builder_.CreateFCmpOGE(lhs.val, rhs.val, "fge")),
                                        TelosType{TypeKind::Bool}};
                            }
                            if (is_u) {
                                return {tag(builder_.CreateICmpUGE(lhs.val, rhs.val, "uge")),
                                        TelosType{TypeKind::Bool}};
                            }
                            return {tag(builder_.CreateICmpSGE(lhs.val, rhs.val, "sge")),
                                    TelosType{TypeKind::Bool}};
                        case BinaryOp::And:
                        case BinaryOp::Or:
                            break;
                    }
                    set_error("Unknown BinaryOp during LLVM lowering");
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                    if (!node.operand) {
                        set_error("Null operand in Cast during LLVM lowering");
                        return {};
                    }
                    TypedValue ov =
                        lower_expr(*node.operand, cur_fn, scopes, depth + 1, allow_move);
                    if (ov.val == nullptr) {
                        return {};
                    }
                    llvm::Type* dst_ty = lower_ssa_type(node.target_type);
                    if (dst_ty == nullptr) {
                        return {};
                    }
                    const TypeKind src_k = unwrap_own(ov.type).kind;
                    const TypeKind dst_k = unwrap_own(node.target_type).kind;
                    if (src_k == dst_k) {
                        return {ov.val, node.target_type};
                    }
                    llvm::Value* res_val = nullptr;
                    if (dst_k == TypeKind::Bool) {
                        if (is_float_kind(src_k)) {
                            res_val = tag(builder_.CreateFCmpUNE(
                                ov.val, llvm::ConstantFP::get(ov.val->getType(), 0.0), "cast.f2b"));
                        } else {
                            res_val = tag(builder_.CreateICmpNE(
                                ov.val, llvm::ConstantInt::get(ov.val->getType(), 0), "cast.i2b"));
                        }
                    } else if (src_k == TypeKind::Bool) {
                        if (is_float_kind(dst_k)) {
                            res_val = tag(builder_.CreateUIToFP(ov.val, dst_ty, "cast.b2f"));
                        } else {
                            res_val = tag(builder_.CreateZExt(ov.val, dst_ty, "cast.b2i"));
                        }
                    } else if (is_float_kind(src_k) && is_float_kind(dst_k)) {
                        if (src_k == TypeKind::F32 && dst_k == TypeKind::F64) {
                            res_val = tag(builder_.CreateFPExt(ov.val, dst_ty, "cast.fpext"));
                        } else {
                            res_val = tag(builder_.CreateFPTrunc(ov.val, dst_ty, "cast.fptrunc"));
                        }
                    } else if (is_float_kind(src_k)) {
                        if (is_signed_int_kind(dst_k)) {
                            res_val = tag(builder_.CreateFPToSI(ov.val, dst_ty, "cast.fptosi"));
                        } else {
                            res_val = tag(builder_.CreateFPToUI(ov.val, dst_ty, "cast.fptoui"));
                        }
                    } else if (is_float_kind(dst_k)) {
                        if (is_signed_int_kind(src_k)) {
                            res_val = tag(builder_.CreateSIToFP(ov.val, dst_ty, "cast.sitofp"));
                        } else {
                            res_val = tag(builder_.CreateUIToFP(ov.val, dst_ty, "cast.uitofp"));
                        }
                    } else {
                        const unsigned src_bits = ov.val->getType()->getIntegerBitWidth();
                        const unsigned dst_bits = dst_ty->getIntegerBitWidth();
                        if (src_bits == dst_bits) {
                            res_val = ov.val;
                        } else if (dst_bits < src_bits) {
                            res_val = tag(builder_.CreateTrunc(ov.val, dst_ty, "cast.trunc"));
                        } else if (is_signed_int_kind(src_k)) {
                            res_val = tag(builder_.CreateSExt(ov.val, dst_ty, "cast.sext"));
                        } else {
                            res_val = tag(builder_.CreateZExt(ov.val, dst_ty, "cast.zext"));
                        }
                    }
                    return {res_val, node.target_type};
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
                        TypedValue av =
                            lower_expr(node.args[k], cur_fn, scopes, depth + 1, /*allow_move=*/true);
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

                    // Mirror ABI sret/byval/zeroext attributes onto call site
                    unsigned llvm_arg_idx = 0;
                    if (abi.ret.kind == AbiKind::SRet) {
                        ci->addParamAttr(
                            0, llvm::Attribute::getWithStructRetType(ctx_, abi.ret.mem_ty));
                        ci->addParamAttr(0, llvm::Attribute::getWithAlignment(ctx_, abi.ret.align));
                        llvm_arg_idx = 1;
                    } else if (abi.ret.kind == AbiKind::Direct &&
                               needs_zext_abi(unwrap_own(abi.ret.telos_type).kind)) {
                        ci->addRetAttr(llvm::Attribute::ZExt);
                    }
                    for (size_t k = 0; k < abi.params.size(); ++k, ++llvm_arg_idx) {
                        if (abi.params[k].kind == AbiKind::ByVal) {
                            ci->addParamAttr(
                                llvm_arg_idx,
                                llvm::Attribute::getWithByValType(ctx_, abi.params[k].mem_ty));
                            ci->addParamAttr(
                                llvm_arg_idx,
                                llvm::Attribute::getWithAlignment(ctx_, abi.params[k].align));
                        } else if (abi.params[k].kind == AbiKind::Direct &&
                                   needs_zext_abi(unwrap_own(abi.params[k].telos_type).kind)) {
                            ci->addParamAttr(llvm_arg_idx, llvm::Attribute::ZExt);
                        }
                    }

                    if (abi.ret.kind == AbiKind::SRet) {
                        llvm::Value* loaded = tag(builder_.CreateAlignedLoad(
                            abi.ret.mem_ty, sret_alloca, abi.ret.align, "call.sret.val"));
                        return finalize_rvalue(
                            loaded, abi.ret.telos_type, cur_fn, allow_move, "call.sret",
                            scopes.size() - 1);
                    }
                    if (abi.ret.telos_type.kind == TypeKind::Void) {
                        return {ci, TelosType{TypeKind::Void}};
                    }
                    llvm::Value* unpacked =
                        unpack_value_from_abi(ci, abi.ret, cur_fn, "call.ret");
                    return finalize_rvalue(
                        unpacked, abi.ret.telos_type, cur_fn, allow_move, "call.ret",
                        scopes.size() - 1);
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
                        TypedValue fv = lower_expr(
                            node.field_values[i], cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (fv.val == nullptr) {
                            return {};
                        }
                        llvm::Value* fptr = tag(builder_.CreateStructGEP(
                            sty, tmp, static_cast<unsigned>(i), sd.fields[i].name));
                        tag(builder_.CreateStore(
                            to_mem_value(fv.val, sd.fields[i].type), fptr));
                    }
                    return finalize_rvalue(
                        tag(builder_.CreateLoad(sty, tmp, node.type_name)),
                        TelosType::make_struct(node.type_name),
                        cur_fn,
                        allow_move,
                        "struct_init",
                        scopes.size() - 1);
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) {
                        set_error("Null base in FieldGet during LLVM lowering");
                        return {};
                    }
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    if (is_addressable_place_expr(*node.base)) {
                        // Address-only projection: NEVER emits a whole-struct CreateLoad
                        // (eliminating data races on sibling fields of structs with Mutex/Atomic).
                        PlacePtr bp = lower_place_ptr(*node.base, cur_fn, scopes, depth + 1);
                        if (bp.ptr == nullptr) {
                            return {};
                        }
                        while ((bp.pointee_type.kind == TypeKind::Own ||
                                bp.pointee_type.kind == TypeKind::Ref ||
                                bp.pointee_type.kind == TypeKind::MutRef ||
                                bp.pointee_type.kind == TypeKind::Box) &&
                               bp.pointee_type.elem) {
                            if (bp.pointee_type.kind == TypeKind::Ref ||
                                bp.pointee_type.kind == TypeKind::MutRef) {
                                bp.rooted_in_borrow = true;
                                bp.owner_alloca = nullptr;
                                bp.owner_live_flag = nullptr;
                                bp.owner_type = TelosType{};
                            }
                            if (bp.pointee_type.kind != TypeKind::Own) {
                                bp.ptr = tag(builder_.CreateLoad(ptr_ty, bp.ptr, "field.deref"));
                            }
                            bp.pointee_type = *bp.pointee_type.elem;
                        }
                        if (bp.pointee_type.kind != TypeKind::Struct) {
                            set_error("FieldGet on non-struct type: " +
                                      type_to_string(bp.pointee_type));
                            return {};
                        }
                        unsigned f_idx = 0;
                        TelosType f_type{};
                        if (!find_struct_field(
                                bp.pointee_type.name, node.field_name, f_idx, f_type)) {
                            return {};
                        }
                        llvm::StructType* sty = lower_struct_type(bp.pointee_type.name);
                        llvm::Type* f_mem_ty = lower_mem_type(f_type);
                        if (sty == nullptr || f_mem_ty == nullptr) {
                            return {};
                        }
                        llvm::Value* fptr = tag(builder_.CreateStructGEP(
                            sty, bp.ptr, f_idx, "field." + node.field_name + ".ptr"));
                        llvm::Value* fval = tag(builder_.CreateLoad(
                            f_mem_ty, fptr, "field." + node.field_name));
                        if (allow_move && type_needs_drop(f_type) && !bp.rooted_in_borrow &&
                            bp.owner_live_flag != nullptr) {
                            emit_partial_move_cleanup(fptr,
                                                      f_mem_ty,
                                                      bp.owner_alloca,
                                                      bp.owner_live_flag,
                                                      bp.owner_type,
                                                      cur_fn);
                            return TypedValue{from_mem_value(fval, f_type), std::move(f_type)};
                        }
                        TypedValue tv;
                        tv.val = from_mem_value(fval, f_type);
                        tv.type = std::move(f_type);
                        tv.owner_alloca = bp.rooted_in_borrow ? nullptr : bp.owner_alloca;
                        tv.owner_live_flag = bp.rooted_in_borrow ? nullptr : bp.owner_live_flag;
                        tv.owner_type = bp.rooted_in_borrow ? TelosType{} : std::move(bp.owner_type);
                        tv.place_ptr = fptr;
                        tv.is_projected = true;
                        tv.rooted_in_borrow = bp.rooted_in_borrow;
                        return tv;
                    }
                    TypedValue bv =
                        lower_expr(*node.base, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (bv.val == nullptr) {
                        return {};
                    }
                    llvm::Value* cur_val = bv.val;
                    llvm::Value* cur_ptr = bv.place_ptr;
                    const TelosType* cur_ty = &bv.type;
                    bool is_ptr = false;
                    bool is_borrowed = bv.rooted_in_borrow;
                    while ((cur_ty->kind == TypeKind::Own || cur_ty->kind == TypeKind::Ref ||
                            cur_ty->kind == TypeKind::MutRef || cur_ty->kind == TypeKind::Box) &&
                           cur_ty->elem) {
                        if (cur_ty->kind == TypeKind::Ref || cur_ty->kind == TypeKind::MutRef) {
                            is_borrowed = true;
                        }
                        if (cur_ty->kind != TypeKind::Own) {
                            if (is_ptr) {
                                cur_val = tag(builder_.CreateLoad(ptr_ty, cur_val, "field.deref"));
                            }
                            cur_ptr = cur_val;
                            is_ptr = true;
                        }
                        cur_ty = cur_ty->elem.get();
                    }
                    if (cur_ty->kind != TypeKind::Struct) {
                        set_error("FieldGet on non-struct type: " + type_to_string(bv.type));
                        return {};
                    }
                    unsigned f_idx = 0;
                    TelosType f_type{};
                    if (!find_struct_field(cur_ty->name, node.field_name, f_idx, f_type)) {
                        return {};
                    }
                    llvm::StructType* sty = lower_struct_type(cur_ty->name);
                    llvm::Type* f_mem_ty = lower_mem_type(f_type);
                    if (sty == nullptr || f_mem_ty == nullptr) {
                        return {};
                    }
                    llvm::Value* fval = nullptr;
                    llvm::Value* leaf_place_ptr = nullptr;
                    if (is_ptr || cur_ptr != nullptr) {
                        llvm::Value* base_struct_ptr = is_ptr ? cur_val : cur_ptr;
                        llvm::Value* fptr = tag(builder_.CreateStructGEP(
                            sty, base_struct_ptr, f_idx, "field." + node.field_name + ".ptr"));
                        fval = tag(builder_.CreateLoad(
                            f_mem_ty, fptr, "field." + node.field_name));
                        leaf_place_ptr = fptr;
                    } else {
                        fval = tag(builder_.CreateExtractValue(
                            cur_val, {f_idx}, "field." + node.field_name));
                    }
                    if (allow_move && type_needs_drop(f_type) && !is_borrowed &&
                        bv.owner_live_flag != nullptr) {
                        emit_partial_move_cleanup(leaf_place_ptr,
                                                  f_mem_ty,
                                                  bv.owner_alloca,
                                                  bv.owner_live_flag,
                                                  bv.owner_type,
                                                  cur_fn);
                        return TypedValue{from_mem_value(fval, f_type), std::move(f_type)};
                    }
                    TypedValue tv;
                    tv.val = from_mem_value(fval, f_type);
                    tv.type = std::move(f_type);
                    tv.owner_alloca = is_borrowed ? nullptr : bv.owner_alloca;
                    tv.owner_live_flag = is_borrowed ? nullptr : bv.owner_live_flag;
                    tv.owner_type = is_borrowed ? TelosType{} : bv.owner_type;
                    tv.place_ptr = leaf_place_ptr;
                    tv.is_projected = true;
                    tv.rooted_in_borrow = is_borrowed;
                    return tv;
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
                        TypedValue pv = lower_expr(
                            *node.payload, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (pv.val == nullptr) {
                            return {};
                        }
                        llvm::Value* payload_ptr =
                            tag(builder_.CreateStructGEP(ety, tmp, 1, "enum.payload"));
                        const TelosType& p_ty =
                            ed.variants[static_cast<size_t>(v_idx)].payload.has_value()
                                ? *ed.variants[static_cast<size_t>(v_idx)].payload
                                : pv.type;
                        tag(builder_.CreateStore(to_mem_value(pv.val, p_ty), payload_ptr));
                    }
                    return finalize_rvalue(
                        tag(builder_.CreateLoad(ety, tmp, node.enum_name)),
                        TelosType::make_enum(node.enum_name),
                        cur_fn,
                        allow_move,
                        "enum_init",
                        scopes.size() - 1);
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
                    TypedValue pv =
                        lower_expr(*node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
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
                    const TelosType& p_ty = is_ok ? node.ok_type : node.err_type;
                    tag(builder_.CreateStore(to_mem_value(pv.val, p_ty), payload_ptr));
                    return finalize_rvalue(
                        tag(builder_.CreateLoad(rty, tmp, is_ok ? "ok" : "err")),
                        TelosType::make_result(node.ok_type, node.err_type),
                        cur_fn,
                        allow_move,
                        is_ok ? "ok" : "err",
                        scopes.size() - 1);
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (!node.slice) {
                        set_error("Null slice in SliceLen");
                        return {};
                    }
                    TypedValue sv =
                        lower_expr(*node.slice, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (sv.val == nullptr) {
                        return {};
                    }
                    const TelosType* elem_ty = nullptr;
                    llvm::Value* sb_val = load_slice_or_buf_value(sv, elem_ty, "SliceLen");
                    if (sb_val == nullptr) {
                        return {};
                    }
                    llvm::Value* len_val =
                        tag(builder_.CreateExtractValue(sb_val, {1}, "slice.len"));
                    return {len_val, TelosType{TypeKind::I64}};
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (!node.buf) {
                        set_error("Null buf in BufLen");
                        return {};
                    }
                    TypedValue sv =
                        lower_expr(*node.buf, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (sv.val == nullptr) {
                        return {};
                    }
                    const TelosType* elem_ty = nullptr;
                    llvm::Value* sb_val = load_slice_or_buf_value(sv, elem_ty, "BufLen");
                    if (sb_val == nullptr) {
                        return {};
                    }
                    llvm::Value* len_val =
                        tag(builder_.CreateExtractValue(sb_val, {1}, "buf.len"));
                    return {len_val, TelosType{TypeKind::I64}};
                } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                    if (!node.slice || !node.index) {
                        set_error("Null operand in SliceIndex");
                        return {};
                    }
                    TypedValue sv =
                        lower_expr(*node.slice, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (sv.val == nullptr) {
                        return {};
                    }
                    TypedValue iv =
                        lower_expr(*node.index, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (iv.val == nullptr) {
                        return {};
                    }
                    const TelosType* elem_ty = nullptr;
                    llvm::Value* sb_val = load_slice_or_buf_value(sv, elem_ty, "SliceIndex");
                    if (sb_val == nullptr || elem_ty == nullptr) {
                        return {};
                    }
                    llvm::Type* elem_mem_ty = lower_mem_type(*elem_ty);
                    if (elem_mem_ty == nullptr) {
                        return {};
                    }
                    llvm::Value* data_ptr =
                        tag(builder_.CreateExtractValue(sb_val, {0}, "slice.data"));
                    llvm::Value* idx64 = iv.val;
                    if (unwrap_own(iv.type).kind == TypeKind::I32) {
                        idx64 = tag(builder_.CreateSExt(
                            iv.val, llvm::Type::getInt64Ty(ctx_), "idx.sext"));
                    }
                    // Z3 proved 0 <= idx64 < len -> zero runtime bounds check!
                    llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                        elem_mem_ty, data_ptr, idx64, "slice.elem.ptr"));
                    llvm::Value* elem_val =
                        tag(builder_.CreateLoad(elem_mem_ty, elem_ptr, "slice.elem"));
                    TypedValue tv;
                    tv.val = from_mem_value(elem_val, *elem_ty);
                    tv.type = *elem_ty;
                    tv.place_ptr = elem_ptr;
                    tv.is_projected = true;
                    tv.rooted_in_borrow = true;  // Element is borrowed from slice/buf!
                    return tv;
                } else if constexpr (std::is_same_v<T, Expr::BufAsSlice> ||
                                     std::is_same_v<T, Expr::BufAsMutSlice>) {
                    constexpr bool is_mut = std::is_same_v<T, Expr::BufAsMutSlice>;
                    const VarSlot* slot = lookup_var(scopes, node.var_name);
                    if (slot == nullptr) {
                        set_error("BufAsSlice/BufAsMutSlice on undeclared variable: " +
                                  node.var_name);
                        return {};
                    }
                    const TelosType* cur = &slot->telos_type;
                    bool is_ref = false;
                    while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::Ref ||
                            cur->kind == TypeKind::MutRef) &&
                           cur->elem) {
                        if (cur->kind == TypeKind::Ref || cur->kind == TypeKind::MutRef) {
                            is_ref = true;
                        }
                        cur = cur->elem.get();
                    }
                    if (cur->kind != TypeKind::Buf || !cur->elem) {
                        set_error("BufAsSlice/BufAsMutSlice on non-buf variable: " + node.var_name);
                        return {};
                    }
                    llvm::StructType* bty = lower_buf_type(*cur->elem);
                    llvm::Value* buf_val = nullptr;
                    if (is_ref) {
                        llvm::Value* buf_ptr = tag(builder_.CreateLoad(
                            llvm::PointerType::getUnqual(ctx_), slot->alloca, node.var_name + ".ptr"));
                        buf_val = tag(builder_.CreateLoad(bty, buf_ptr, node.var_name + ".buf"));
                    } else {
                        buf_val = tag(builder_.CreateLoad(bty, slot->alloca, node.var_name + ".buf"));
                    }
                    llvm::Value* data_ptr =
                        tag(builder_.CreateExtractValue(buf_val, {0}, "buf.data"));
                    llvm::Value* len_val =
                        tag(builder_.CreateExtractValue(buf_val, {1}, "buf.len"));
                    llvm::StructType* target_sty = is_mut ? lower_mut_slice_type(*cur->elem)
                                                          : lower_slice_type(*cur->elem);
                    llvm::Value* res = llvm::PoisonValue::get(target_sty);
                    res = tag(builder_.CreateInsertValue(res, data_ptr, {0}, "as_slice.data"));
                    res = tag(builder_.CreateInsertValue(res, len_val, {1}, "as_slice.len"));
                    return {res,
                            is_mut ? TelosType::make_mut_slice(*cur->elem)
                                   : TelosType::make_slice(*cur->elem)};
                } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                    if (!node.value) {
                        set_error("Null value in BoxNew during LLVM lowering");
                        return {};
                    }
                    TypedValue vv =
                        lower_expr(*node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (vv.val == nullptr) {
                        return {};
                    }
                    llvm::Type* elem_mem_ty = lower_mem_type(node.elem_type);
                    if (elem_mem_ty == nullptr) {
                        return {};
                    }
                    const TelosType box_ty = TelosType::make_box(node.elem_type);
                    const TelosType err_ty{TypeKind::I32};
                    llvm::StructType* rty = lower_result_type(box_ty, err_ty);
                    if (rty == nullptr) {
                        return {};
                    }
                    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
                    const uint64_t alloc_bytes =
                        std::max<uint64_t>(1, dl.getTypeAllocSize(elem_mem_ty));
                    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);

                    llvm::Value* mem_val = to_mem_value(vv.val, node.elem_type);
                    llvm::Value* raw_ptr = tag(builder_.CreateCall(
                        get_or_declare_malloc(),
                        {llvm::ConstantInt::get(i64_ty, alloc_bytes)},
                        "box.raw"));
                    llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                        raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "box.isnull"));

                    llvm::AllocaInst* res_alloca =
                        create_entry_alloca(cur_fn, rty, "box_new.res");
                    tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                    llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "box.ok", cur_fn);
                    llvm::BasicBlock* err_bb = llvm::BasicBlock::Create(ctx_, "box.err", cur_fn);
                    llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "box.done", cur_fn);
                    tag(builder_.CreateCondBr(is_null, err_bb, ok_bb));

                    builder_.SetInsertPoint(ok_bb);
                    tag(builder_.CreateStore(mem_val, raw_ptr));
                    llvm::Value* ok_tag_ptr =
                        tag(builder_.CreateStructGEP(rty, res_alloca, 0, "box.ok.tag"));
                    tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag_ptr));
                    llvm::Value* ok_pay_ptr =
                        tag(builder_.CreateStructGEP(rty, res_alloca, 1, "box.ok.payload"));
                    tag(builder_.CreateStore(raw_ptr, ok_pay_ptr));
                    tag(builder_.CreateBr(done_bb));

                    builder_.SetInsertPoint(err_bb);
                    if (type_needs_drop(node.elem_type)) {
                        llvm::AllocaInst* oom_tmp =
                            create_entry_alloca(cur_fn, elem_mem_ty, "box.oom.drop");
                        tag(builder_.CreateStore(mem_val, oom_tmp));
                        emit_drop_value(oom_tmp, node.elem_type, cur_fn, 0);
                    }
                    llvm::Value* err_tag_ptr =
                        tag(builder_.CreateStructGEP(rty, res_alloca, 0, "box.err.tag"));
                    tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag_ptr));
                    llvm::Value* err_pay_ptr =
                        tag(builder_.CreateStructGEP(rty, res_alloca, 1, "box.err.payload"));
                    tag(builder_.CreateStore(
                        llvm::ConstantInt::getSigned(i32_ty, -1), err_pay_ptr));
                    tag(builder_.CreateBr(done_bb));

                    builder_.SetInsertPoint(done_bb);
                    return finalize_rvalue(
                        tag(builder_.CreateLoad(rty, res_alloca, "box_new")),
                        TelosType::make_result(box_ty, err_ty),
                        cur_fn,
                        allow_move,
                        "box_new",
                        scopes.size() - 1);
                } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                    if (!node.len) {
                        set_error("Null len in BufAlloc during LLVM lowering");
                        return {};
                    }
                    TypedValue lv =
                        lower_expr(*node.len, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (lv.val == nullptr) {
                        return {};
                    }
                    llvm::Type* elem_mem_ty = lower_mem_type(node.elem_type);
                    if (elem_mem_ty == nullptr) {
                        return {};
                    }
                    const TelosType buf_ty = TelosType::make_buf(node.elem_type);
                    const TelosType err_ty{TypeKind::I32};
                    llvm::StructType* bty = lower_buf_type(node.elem_type);
                    llvm::StructType* rty = lower_result_type(buf_ty, err_ty);
                    if (bty == nullptr || rty == nullptr) {
                        return {};
                    }

                    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    llvm::Value* len64 = lv.val;
                    if (unwrap_own(lv.type).kind == TypeKind::I32) {
                        len64 = tag(builder_.CreateSExt(lv.val, i64_ty, "buf.len.sext"));
                    }

                    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
                    const uint64_t elem_size =
                        std::max<uint64_t>(1, dl.getTypeAllocSize(elem_mem_ty));
                    llvm::Value* is_neg = tag(builder_.CreateICmpSLT(
                        len64, llvm::ConstantInt::getSigned(i64_ty, 0), "buf.neg"));
                    llvm::Function* smul_ov = llvm::Intrinsic::getDeclaration(
                        llvm_mod_.get(), llvm::Intrinsic::smul_with_overflow, {i64_ty});
                    llvm::Value* mul_pair = tag(builder_.CreateCall(
                        smul_ov,
                        {len64, llvm::ConstantInt::get(i64_ty, elem_size)},
                        "buf.mul"));
                    llvm::Value* total_bytes =
                        tag(builder_.CreateExtractValue(mul_pair, {0}, "buf.bytes"));
                    llvm::Value* mul_overflow =
                        tag(builder_.CreateExtractValue(mul_pair, {1}, "buf.mul.ov"));
                    llvm::Value* bad_len = tag(builder_.CreateOr(is_neg, mul_overflow, "buf.bad"));

                    llvm::AllocaInst* res_alloca =
                        create_entry_alloca(cur_fn, rty, "buf_alloc.res");
                    tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                    llvm::BasicBlock* alloc_bb =
                        llvm::BasicBlock::Create(ctx_, "buf.alloc", cur_fn);
                    llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "buf.ok", cur_fn);
                    llvm::BasicBlock* err_bb = llvm::BasicBlock::Create(ctx_, "buf.err", cur_fn);
                    llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "buf.done", cur_fn);
                    tag(builder_.CreateCondBr(bad_len, err_bb, alloc_bb));

                    builder_.SetInsertPoint(alloc_bb);
                    llvm::Value* is_zero = tag(builder_.CreateICmpEQ(
                        total_bytes, llvm::ConstantInt::get(i64_ty, 0), "buf.zero"));
                    llvm::Value* req_bytes = tag(builder_.CreateSelect(
                        is_zero, llvm::ConstantInt::get(i64_ty, 1), total_bytes, "buf.req"));
                    llvm::Value* raw_ptr = tag(builder_.CreateCall(
                        get_or_declare_malloc(), {req_bytes}, "buf.raw"));
                    llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                        raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "buf.isnull"));
                    tag(builder_.CreateCondBr(is_null, err_bb, ok_bb));

                    builder_.SetInsertPoint(ok_bb);
                    if (type_needs_drop(node.elem_type)) {
                        tag(builder_.CreateMemSet(
                            raw_ptr, builder_.getInt8(0), req_bytes, llvm::MaybeAlign(1)));
                    }
                    llvm::Value* buf_val = llvm::PoisonValue::get(bty);
                    buf_val = tag(builder_.CreateInsertValue(buf_val, raw_ptr, {0}, "buf.p0"));
                    buf_val = tag(builder_.CreateInsertValue(buf_val, len64, {1}, "buf.p1"));
                    llvm::Value* ok_tag_ptr =
                        tag(builder_.CreateStructGEP(rty, res_alloca, 0, "buf.ok.tag"));
                    tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag_ptr));
                    llvm::Value* ok_pay_ptr =
                        tag(builder_.CreateStructGEP(rty, res_alloca, 1, "buf.ok.payload"));
                    tag(builder_.CreateStore(buf_val, ok_pay_ptr));
                    tag(builder_.CreateBr(done_bb));

                    builder_.SetInsertPoint(err_bb);
                    llvm::Value* err_tag_ptr =
                        tag(builder_.CreateStructGEP(rty, res_alloca, 0, "buf.err.tag"));
                    tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag_ptr));
                    llvm::Value* err_pay_ptr =
                        tag(builder_.CreateStructGEP(rty, res_alloca, 1, "buf.err.payload"));
                    tag(builder_.CreateStore(
                        llvm::ConstantInt::getSigned(i32_ty, -1), err_pay_ptr));
                    tag(builder_.CreateBr(done_bb));

                    builder_.SetInsertPoint(done_bb);
                    return finalize_rvalue(
                        tag(builder_.CreateLoad(rty, res_alloca, "buf_alloc")),
                        TelosType::make_result(buf_ty, err_ty),
                        cur_fn,
                        allow_move,
                        "buf_alloc",
                        scopes.size() - 1);
                } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                     std::is_same_v<T, Expr::BorrowMut>) {
                    constexpr bool is_mut = std::is_same_v<T, Expr::BorrowMut>;
                    if (const VarSlot* slot = lookup_var(scopes, node.var_name)) {
                        TelosType ref_ty = is_mut ? TelosType::make_mut_ref(slot->telos_type)
                                                  : TelosType::make_ref(slot->telos_type);
                        TypedValue tv;
                        tv.val = slot->alloca;
                        tv.type = std::move(ref_ty);
                        tv.place_ptr = slot->alloca;
                        tv.rooted_in_borrow = true;
                        return tv;
                    }
                    if (auto git = global_ptrs_.find(node.var_name); git != global_ptrs_.end()) {
                        if (is_mut) {
                            set_error("Cannot mutably borrow GlobalDecl '" + node.var_name + "'");
                            return {};
                        }
                        TypedValue tv;
                        tv.val = git->second.gv;
                        tv.type = TelosType::make_ref(git->second.telos_type);
                        tv.place_ptr = git->second.gv;
                        tv.rooted_in_borrow = true;
                        return tv;
                    }
                    set_error("Borrow of undeclared variable during LLVM lowering: " +
                              node.var_name);
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) {
                        set_error("Null operand in Deref during LLVM lowering");
                        return {};
                    }
                    TypedValue ov =
                        lower_expr(*node.operand, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (ov.val == nullptr) {
                        return {};
                    }
                    const TelosType& u_op = unwrap_own(ov.type);
                    if ((u_op.kind != TypeKind::Ref && u_op.kind != TypeKind::MutRef &&
                         u_op.kind != TypeKind::Box) ||
                        !u_op.elem) {
                        set_error("Deref on non-borrow/box type: " + type_to_string(ov.type));
                        return {};
                    }
                    llvm::Type* elem_mem_ty = lower_mem_type(*u_op.elem);
                    if (elem_mem_ty == nullptr) {
                        return {};
                    }
                    llvm::Value* raw = tag(builder_.CreateLoad(elem_mem_ty, ov.val, "deref"));
                    const bool is_borrowed =
                        ov.rooted_in_borrow || u_op.kind == TypeKind::Ref ||
                        u_op.kind == TypeKind::MutRef;
                    if (allow_move && u_op.kind == TypeKind::Box && type_needs_drop(*u_op.elem) &&
                        !is_borrowed && ov.owner_live_flag != nullptr) {
                        emit_partial_move_cleanup(ov.val,
                                                  elem_mem_ty,
                                                  ov.owner_alloca,
                                                  ov.owner_live_flag,
                                                  ov.owner_type,
                                                  cur_fn);
                        return TypedValue{from_mem_value(raw, *u_op.elem), *u_op.elem};
                    }
                    TypedValue tv;
                    tv.val = from_mem_value(raw, *u_op.elem);
                    tv.type = *u_op.elem;
                    tv.owner_alloca = is_borrowed ? nullptr : ov.owner_alloca;
                    tv.owner_live_flag = is_borrowed ? nullptr : ov.owner_live_flag;
                    tv.owner_type = is_borrowed ? TelosType{} : ov.owner_type;
                    tv.place_ptr = ov.val;
                    tv.is_projected = true;
                    tv.rooted_in_borrow = is_borrowed;
                    return tv;
                } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                    if (!require_x86_64_linux("MutexNew")) {
                        return {};
                    }
                    if (!node.init) {
                        set_error("Null init in MutexNew during LLVM lowering");
                        return {};
                    }
                    TypedValue iv =
                        lower_expr(*node.init, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (iv.val == nullptr) {
                        return {};
                    }
                    llvm::StructType* mty = lower_mutex_type(node.elem_type);
                    if (mty == nullptr) {
                        return {};
                    }
                    llvm::AllocaInst* tmp = create_entry_alloca(cur_fn, mty, "mutex_new");
                    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
                    tmp->setAlignment(
                        llvm::Align(std::max<uint64_t>(8u, dl.getABITypeAlign(mty).value())));
                    // Zero-init sets [5 x i64] field 0 to PTHREAD_MUTEX_INITIALIZER (all zeros).
                    tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(mty), tmp));
                    llvm::Value* data_ptr =
                        tag(builder_.CreateStructGEP(mty, tmp, 1, "mutex_new.data"));
                    tag(builder_.CreateStore(to_mem_value(iv.val, node.elem_type), data_ptr));
                    return finalize_rvalue(
                        tag(builder_.CreateLoad(mty, tmp, "mutex_new.val")),
                        TelosType::make_mutex(node.elem_type),
                        cur_fn,
                        allow_move,
                        "mutex_new",
                        scopes.size() - 1);
                } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                    if (!node.init) {
                        set_error("Null init in AtomicNew during LLVM lowering");
                        return {};
                    }
                    TypedValue iv =
                        lower_expr(*node.init, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (iv.val == nullptr) {
                        return {};
                    }
                    return TypedValue{
                        to_mem_value(iv.val, node.elem_type),
                        TelosType::make_atomic(node.elem_type)};
                } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                    if (!node.target) {
                        set_error("Null target in AtomicLoad during LLVM lowering");
                        return {};
                    }
                    SyncTarget tgt = lower_atomic_ptr(*node.target, cur_fn, scopes, depth + 1);
                    if (tgt.ptr == nullptr) {
                        return {};
                    }
                    llvm::Type* mem_ty = lower_mem_type(tgt.elem_type);
                    if (mem_ty == nullptr) {
                        return {};
                    }
                    const uint64_t sz =
                        std::max<uint64_t>(1u, llvm_mod_->getDataLayout().getTypeAllocSize(mem_ty));
                    llvm::LoadInst* ld = builder_.CreateLoad(mem_ty, tgt.ptr, "atomic_ld");
                    ld->setAtomic(to_llvm_ordering(node.order));
                    ld->setAlignment(llvm::Align(sz));
                    tag(ld);
                    return TypedValue{from_mem_value(ld, tgt.elem_type), std::move(tgt.elem_type)};
                } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                    if (!node.target || !node.delta) {
                        set_error("Null operand in AtomicFetchAdd during LLVM lowering");
                        return {};
                    }
                    SyncTarget tgt = lower_atomic_ptr(*node.target, cur_fn, scopes, depth + 1);
                    if (tgt.ptr == nullptr) {
                        return {};
                    }
                    TypedValue dv =
                        lower_expr(*node.delta, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (dv.val == nullptr) {
                        return {};
                    }
                    llvm::Type* mem_ty = lower_mem_type(tgt.elem_type);
                    if (mem_ty == nullptr) {
                        return {};
                    }
                    const uint64_t sz =
                        std::max<uint64_t>(1u, llvm_mod_->getDataLayout().getTypeAllocSize(mem_ty));
                    llvm::AtomicRMWInst* rmw = builder_.CreateAtomicRMW(
                        llvm::AtomicRMWInst::Add,
                        tgt.ptr,
                        dv.val,
                        llvm::Align(sz),
                        to_llvm_ordering(node.order));
                    rmw->setName("atomic_fadd");
                    tag(rmw);
                    return TypedValue{rmw, std::move(tgt.elem_type)};
                } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                    if (!node.target || !node.expected || !node.desired) {
                        set_error("Null operand in AtomicCas during LLVM lowering");
                        return {};
                    }
                    SyncTarget tgt = lower_atomic_ptr(*node.target, cur_fn, scopes, depth + 1);
                    if (tgt.ptr == nullptr) {
                        return {};
                    }
                    TypedValue ev =
                        lower_expr(*node.expected, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (ev.val == nullptr) {
                        return {};
                    }
                    TypedValue dv =
                        lower_expr(*node.desired, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (dv.val == nullptr) {
                        return {};
                    }
                    llvm::Type* mem_ty = lower_mem_type(tgt.elem_type);
                    if (mem_ty == nullptr) {
                        return {};
                    }
                    const uint64_t sz =
                        std::max<uint64_t>(1u, llvm_mod_->getDataLayout().getTypeAllocSize(mem_ty));
                    llvm::AtomicCmpXchgInst* cmpx = builder_.CreateAtomicCmpXchg(
                        tgt.ptr,
                        to_mem_value(ev.val, tgt.elem_type),
                        to_mem_value(dv.val, tgt.elem_type),
                        llvm::Align(sz),
                        to_llvm_ordering(node.success_order),
                        to_llvm_ordering(node.failure_order));
                    cmpx->setName("atomic_cas");
                    tag(cmpx);
                    llvm::Value* ok_bit =
                        tag(builder_.CreateExtractValue(cmpx, {1}, "cas_ok"));
                    return TypedValue{ok_bit, TelosType{TypeKind::Bool}};
                } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                    if (!require_x86_64_linux("Spawn")) {
                        return {};
                    }
                    auto it = callee_map_.find(node.callee_id);
                    auto abi_it = callee_abi_.find(node.callee_id);
                    if (it == callee_map_.end() || abi_it == callee_abi_.end()) {
                        set_error("Unknown spawn callee_id during LLVM lowering: " +
                                  node.callee_id);
                        return {};
                    }
                    llvm::Function* callee = it->second;
                    const FnAbi& abi = abi_it->second;
                    if (node.args.size() != abi.params.size()) {
                        set_error("Argument count mismatch spawning " + node.callee_id);
                        return {};
                    }

                    // Packet layout: field 0 is ALWAYS result (<ret_mem_ty_or_i8>) at offset 0 so
                    // Join(handle_var) works uniformly across If/Match branches; fields 1..N are args.
                    llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
                    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    const bool is_void_ret = (abi.ret.telos_type.kind == TypeKind::Void);
                    std::vector<llvm::Type*> pkt_fields;
                    pkt_fields.reserve(1 + abi.params.size());
                    pkt_fields.push_back(is_void_ret ? i8_ty : abi.ret.mem_ty);
                    for (const auto& pabi : abi.params) {
                        pkt_fields.push_back(pabi.mem_ty);
                    }

                    const uint64_t spawn_id = spawn_counter_++;
                    llvm::StructType* pkt_ty = llvm::StructType::create(
                        ctx_, pkt_fields, "telos.spawn.pkt." + std::to_string(spawn_id));
                    // Zero-malloc: allocate packet directly in caller's entry block!
                    llvm::AllocaInst* pkt_alloca = create_entry_alloca(
                        cur_fn, pkt_ty, "spawn.pkt." + std::to_string(spawn_id));
                    tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(pkt_ty), pkt_alloca));

                    for (size_t k = 0; k < node.args.size(); ++k) {
                        TypedValue av =
                            lower_expr(node.args[k], cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (av.val == nullptr) {
                            return {};
                        }
                        llvm::Value* arg_ptr = tag(builder_.CreateStructGEP(
                            pkt_ty,
                            pkt_alloca,
                            static_cast<unsigned>(1 + k),
                            "spawn.arg." + std::to_string(k)));
                        tag(builder_.CreateStore(
                            to_mem_value(av.val, abi.params[k].telos_type), arg_ptr));
                    }

                    // Emit private trampoline: internal ptr @__telos_spawn_trampoline_<N>(ptr %raw_pkt)
                    auto* tramp_fty =
                        llvm::FunctionType::get(ptr_ty, {ptr_ty}, /*isVarArg=*/false);
                    auto* tramp_fn = llvm::Function::Create(
                        tramp_fty,
                        llvm::Function::InternalLinkage,
                        "__telos_spawn_trampoline_" + std::to_string(spawn_id),
                        llvm_mod_.get());
                    tramp_fn->addFnAttr(llvm::Attribute::NoUnwind);
                    tramp_fn->addFnAttr("target-cpu", cpu_);

                    {
                        llvm::BasicBlock* saved_bb = builder_.GetInsertBlock();
                        llvm::BasicBlock::iterator saved_pt = builder_.GetInsertPoint();
                        llvm::MDNode* saved_md = current_md_;
                        current_md_ = nullptr;

                        llvm::BasicBlock* tramp_entry =
                            llvm::BasicBlock::Create(ctx_, "entry", tramp_fn);
                        builder_.SetInsertPoint(tramp_entry);
                        llvm::Value* raw_pkt = &(*tramp_fn->arg_begin());
                        raw_pkt->setName("raw_pkt");

                        std::vector<llvm::Value*> call_args;
                        call_args.reserve(
                            abi.params.size() + (abi.ret.kind == AbiKind::SRet ? 1 : 0));

                        llvm::AllocaInst* sret_alloca = nullptr;
                        if (abi.ret.kind == AbiKind::SRet) {
                            sret_alloca =
                                create_entry_alloca(tramp_fn, abi.ret.mem_ty, "tramp.sret");
                            call_args.push_back(sret_alloca);
                        }

                        for (size_t k = 0; k < abi.params.size(); ++k) {
                            llvm::Value* arg_ptr = builder_.CreateStructGEP(
                                pkt_ty,
                                raw_pkt,
                                static_cast<unsigned>(1 + k),
                                "tramp.arg.ptr." + std::to_string(k));
                            llvm::Value* mem_val = builder_.CreateLoad(
                                abi.params[k].mem_ty,
                                arg_ptr,
                                "tramp.arg.mem." + std::to_string(k));
                            llvm::Value* ssa_val =
                                from_mem_value(mem_val, abi.params[k].telos_type);
                            llvm::Value* packed = pack_value_for_abi(
                                ssa_val, abi.params[k], tramp_fn, "tramp.arg" + std::to_string(k));
                            call_args.push_back(packed);
                        }

                        llvm::CallInst* ci = callee->getReturnType()->isVoidTy()
                                                 ? builder_.CreateCall(callee, call_args)
                                                 : builder_.CreateCall(callee, call_args, "call");

                        unsigned llvm_arg_idx = 0;
                        if (abi.ret.kind == AbiKind::SRet) {
                            ci->addParamAttr(
                                0, llvm::Attribute::getWithStructRetType(ctx_, abi.ret.mem_ty));
                            ci->addParamAttr(
                                0, llvm::Attribute::getWithAlignment(ctx_, abi.ret.align));
                            llvm_arg_idx = 1;
                        } else if (abi.ret.kind == AbiKind::Direct &&
                                   needs_zext_abi(unwrap_own(abi.ret.telos_type).kind)) {
                            ci->addRetAttr(llvm::Attribute::ZExt);
                        }
                        for (size_t k = 0; k < abi.params.size(); ++k, ++llvm_arg_idx) {
                            if (abi.params[k].kind == AbiKind::ByVal) {
                                ci->addParamAttr(
                                    llvm_arg_idx,
                                    llvm::Attribute::getWithByValType(ctx_, abi.params[k].mem_ty));
                                ci->addParamAttr(
                                    llvm_arg_idx,
                                    llvm::Attribute::getWithAlignment(ctx_, abi.params[k].align));
                            } else if (abi.params[k].kind == AbiKind::Direct &&
                                       needs_zext_abi(unwrap_own(abi.params[k].telos_type).kind)) {
                                ci->addParamAttr(llvm_arg_idx, llvm::Attribute::ZExt);
                            }
                        }

                        if (!is_void_ret) {
                            llvm::Value* ret_val = nullptr;
                            if (abi.ret.kind == AbiKind::SRet) {
                                ret_val = builder_.CreateAlignedLoad(
                                    abi.ret.mem_ty, sret_alloca, abi.ret.align, "tramp.sret.val");
                            } else {
                                ret_val =
                                    unpack_value_from_abi(ci, abi.ret, tramp_fn, "tramp.ret");
                            }
                            llvm::Value* res_ptr =
                                builder_.CreateStructGEP(pkt_ty, raw_pkt, 0, "tramp.res.ptr");
                            builder_.CreateStore(
                                to_mem_value(ret_val, abi.ret.telos_type), res_ptr);
                        }

                        builder_.CreateRet(llvm::ConstantPointerNull::get(ptr_ty));

                        current_md_ = saved_md;
                        builder_.SetInsertPoint(saved_bb, saved_pt);
                    }

                    llvm::AllocaInst* tid_alloca = create_entry_alloca(
                        cur_fn, i64_ty, "spawn.tid." + std::to_string(spawn_id));
                    tag(builder_.CreateStore(llvm::ConstantInt::get(i64_ty, 0), tid_alloca));
                    llvm::Value* null_ptr = llvm::ConstantPointerNull::get(ptr_ty);
                    llvm::CallInst* spawn_rc = tag(builder_.CreateCall(
                        get_or_declare_pthread_create(),
                        {tid_alloca, null_ptr, tramp_fn, pkt_alloca},
                        "spawn.rc"));
                    llvm::Value* spawn_failed = tag(builder_.CreateICmpNE(
                        spawn_rc,
                        llvm::ConstantInt::get(llvm::Type::getInt32Ty(ctx_), 0),
                        "spawn.fail"));
                    llvm::BasicBlock* trap_bb =
                        llvm::BasicBlock::Create(ctx_, "spawn.trap", cur_fn);
                    llvm::BasicBlock* ok_bb =
                        llvm::BasicBlock::Create(ctx_, "spawn.ok", cur_fn);
                    tag(builder_.CreateCondBr(spawn_failed, trap_bb, ok_bb));

                    builder_.SetInsertPoint(trap_bb);
                    llvm::Function* trap_fn =
                        llvm::Intrinsic::getDeclaration(llvm_mod_.get(), llvm::Intrinsic::trap);
                    tag(builder_.CreateCall(trap_fn));
                    tag(builder_.CreateUnreachable());

                    builder_.SetInsertPoint(ok_bb);
                    llvm::Value* tid_val =
                        tag(builder_.CreateLoad(i64_ty, tid_alloca, "spawn.tid"));

                    llvm::StructType* th_ty = lower_thread_handle_type(abi.ret.telos_type);
                    if (th_ty == nullptr) {
                        return {};
                    }
                    llvm::Value* handle_val = llvm::PoisonValue::get(th_ty);
                    handle_val = tag(builder_.CreateInsertValue(handle_val, tid_val, {0}, "th.tid"));
                    handle_val =
                        tag(builder_.CreateInsertValue(handle_val, pkt_alloca, {1}, "th.pkt"));
                    return TypedValue{
                        handle_val, TelosType::make_thread_handle(abi.ret.telos_type)};
                } else if constexpr (std::is_same_v<T, Expr::Join>) {
                    if (!require_x86_64_linux("Join")) {
                        return {};
                    }
                    const VarSlot* slot = lookup_var(scopes, node.handle_var);
                    if (slot == nullptr) {
                        set_error("Join on undeclared variable during LLVM lowering: " +
                                  node.handle_var);
                        return {};
                    }
                    const TelosType& u_slot = unwrap_own(slot->telos_type);
                    if (u_slot.kind != TypeKind::ThreadHandle || !u_slot.elem) {
                        set_error("Join on non-ThreadHandle variable '" + node.handle_var + "'");
                        return {};
                    }
                    const TelosType ret_ty = *u_slot.elem;
                    llvm::StructType* th_ty = lower_thread_handle_type(ret_ty);
                    if (th_ty == nullptr) {
                        return {};
                    }
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    llvm::Value* handle_val =
                        tag(builder_.CreateLoad(th_ty, slot->alloca, node.handle_var + ".val"));
                    llvm::Value* tid = tag(builder_.CreateExtractValue(handle_val, {0}, "join.tid"));
                    llvm::Value* pkt_ptr =
                        tag(builder_.CreateExtractValue(handle_val, {1}, "join.pkt"));
                    llvm::CallInst* join_call = tag(builder_.CreateCall(
                        get_or_declare_pthread_join(),
                        {tid, llvm::ConstantPointerNull::get(ptr_ty)},
                        "join.rc"));
                    if (ret_ty.kind == TypeKind::Void) {
                        return TypedValue{join_call, TelosType{TypeKind::Void}};
                    }
                    llvm::Type* ret_mem_ty = lower_mem_type(ret_ty);
                    if (ret_mem_ty == nullptr) {
                        return {};
                    }
                    // Result is always field 0 at byte offset 0 of pkt_ptr!
                    llvm::Value* mem_res =
                        tag(builder_.CreateLoad(ret_mem_ty, pkt_ptr, "join.res.mem"));
                    return finalize_rvalue(
                        from_mem_value(mem_res, ret_ty), ret_ty, cur_fn, allow_move, "join.res",
                        scopes.size() - 1);
                } else {
                    set_error("Unsupported v0.4 expression in LLVM lowering");
                    return {};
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
                        const size_t temp_mark = temp_drops_.size();
                        llvm::Type* var_ty = lower_mem_type(node.type);
                        if (var_ty == nullptr) {
                            return false;
                        }
                        // Evaluate initializer BEFORE binding `node.name` into current scope.
                        llvm::Value* init_val = nullptr;
                        if (node.init.has_value()) {
                            TypedValue iv = lower_expr(
                                *node.init, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                            if (iv.val == nullptr) {
                                temp_drops_.resize(temp_mark);
                                return false;
                            }
                            init_val = to_mem_value(iv.val, node.type);
                        }
                        llvm::AllocaInst* alloca = create_entry_alloca(cur_fn, var_ty, node.name);
                        const TypeKind unwrapped_let_k = unwrap_own(node.type).kind;
                        if (unwrapped_let_k == TypeKind::Atomic) {
                            const uint64_t sz = std::max<uint64_t>(
                                1u, llvm_mod_->getDataLayout().getTypeAllocSize(var_ty));
                            alloca->setAlignment(llvm::Align(sz));
                        } else if (unwrapped_let_k == TypeKind::Mutex) {
                            const uint64_t al = std::max<uint64_t>(
                                8u, llvm_mod_->getDataLayout().getABITypeAlign(var_ty).value());
                            alloca->setAlignment(llvm::Align(al));
                        }
                        if (init_val != nullptr) {
                            tag(builder_.CreateStore(init_val, alloca));
                        } else if (type_needs_drop(node.type)) {
                            // Zero-initialize uninitialized droppable allocas so subsequent
                            // FieldSet/DerefAssign never drop uninitialized stack garbage.
                            tag(builder_.CreateStore(llvm::Constant::getNullValue(var_ty), alloca));
                        }
                        llvm::AllocaInst* live_flag = register_drop_slot(
                            node.name,
                            node.type,
                            alloca,
                            cur_fn,
                            scopes.size() - 1,
                            /*initially_live=*/node.init.has_value());
                        scopes.back()[node.name] = VarSlot{alloca, var_ty, node.type, live_flag};
                        flush_temp_drops(temp_mark, cur_fn);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                        const size_t temp_mark = temp_drops_.size();
                        TypedValue val =
                            lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (val.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        const VarSlot* slot = lookup_var(scopes, node.name);
                        if (slot == nullptr) {
                            temp_drops_.resize(temp_mark);
                            set_error("Assignment to undeclared variable during LLVM lowering: " +
                                      node.name);
                            return false;
                        }
                        if (slot->live_flag != nullptr) {
                            emit_drop_slot_ptr(slot->alloca,
                                               slot->live_flag,
                                               slot->telos_type,
                                               cur_fn,
                                               node.name + ".overwrite");
                        }
                        tag(builder_.CreateStore(
                            to_mem_value(val.val, slot->telos_type), slot->alloca));
                        if (slot->live_flag != nullptr) {
                            tag(builder_.CreateStore(
                                llvm::ConstantInt::get(llvm::Type::getInt8Ty(ctx_), 1),
                                slot->live_flag));
                        }
                        flush_temp_drops(temp_mark, cur_fn);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                        const size_t temp_mark = temp_drops_.size();
                        TypedValue vv =
                            lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (vv.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        const VarSlot* slot = lookup_var(scopes, node.var_name);
                        if (slot == nullptr) {
                            temp_drops_.resize(temp_mark);
                            set_error("FieldSet on undeclared variable during LLVM lowering: " +
                                      node.var_name);
                            return false;
                        }
                        llvm::Value* base_ptr = slot->alloca;
                        const TelosType* struct_ty = &slot->telos_type;
                        llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                        while ((struct_ty->kind == TypeKind::MutRef ||
                                struct_ty->kind == TypeKind::Own ||
                                struct_ty->kind == TypeKind::Box) &&
                               struct_ty->elem) {
                            if (struct_ty->kind == TypeKind::MutRef ||
                                struct_ty->kind == TypeKind::Box) {
                                base_ptr = tag(builder_.CreateLoad(
                                    ptr_ty, base_ptr, node.var_name + ".ptr"));
                            }
                            struct_ty = struct_ty->elem.get();
                        }
                        if (struct_ty->kind != TypeKind::Struct) {
                            temp_drops_.resize(temp_mark);
                            set_error("FieldSet on non-struct variable '" + node.var_name + "'");
                            return false;
                        }
                        unsigned f_idx = 0;
                        TelosType f_type{};
                        if (!find_struct_field(struct_ty->name, node.field_name, f_idx, f_type)) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        llvm::StructType* sty = lower_struct_type(struct_ty->name);
                        if (sty == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        llvm::Value* fptr = tag(builder_.CreateStructGEP(
                            sty, base_ptr, f_idx, node.field_name + ".ptr"));
                        if (type_needs_drop(f_type)) {
                            emit_drop_value(fptr, f_type, cur_fn, 0);
                        }
                        tag(builder_.CreateStore(to_mem_value(vv.val, f_type), fptr));
                        flush_temp_drops(temp_mark, cur_fn);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                        const size_t temp_mark = temp_drops_.size();
                        TypedValue vv =
                            lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (vv.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        const VarSlot* slot = lookup_var(scopes, node.var_name);
                        if (slot == nullptr) {
                            temp_drops_.resize(temp_mark);
                            set_error("DerefAssign on undeclared variable during LLVM lowering: " +
                                      node.var_name);
                            return false;
                        }
                        const TelosType& u_slot = unwrap_own(slot->telos_type);
                        if ((u_slot.kind != TypeKind::MutRef && u_slot.kind != TypeKind::Box) ||
                            !u_slot.elem) {
                            temp_drops_.resize(temp_mark);
                            set_error("DerefAssign on non-mut_ref/box variable: " + node.var_name);
                            return false;
                        }
                        llvm::Value* target_ptr = tag(builder_.CreateLoad(
                            llvm::PointerType::getUnqual(ctx_),
                            slot->alloca,
                            node.var_name + ".ptr"));
                        if (type_needs_drop(*u_slot.elem)) {
                            emit_drop_value(target_ptr, *u_slot.elem, cur_fn, 0);
                        }
                        tag(builder_.CreateStore(
                            to_mem_value(vv.val, *u_slot.elem), target_ptr));
                        flush_temp_drops(temp_mark, cur_fn);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                        const size_t temp_mark = temp_drops_.size();
                        TypedValue iv =
                            lower_expr(node.index, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (iv.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        TypedValue vv =
                            lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (vv.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        const VarSlot* slot = lookup_var(scopes, node.var_name);
                        if (slot == nullptr) {
                            temp_drops_.resize(temp_mark);
                            set_error("SliceSet on undeclared variable during LLVM lowering: " +
                                      node.var_name);
                            return false;
                        }
                        const TelosType* cur = &slot->telos_type;
                        bool is_mut_ref = false;
                        while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::MutRef) &&
                               cur->elem) {
                            if (cur->kind == TypeKind::MutRef) {
                                is_mut_ref = true;
                            }
                            cur = cur->elem.get();
                        }
                        if ((cur->kind != TypeKind::MutSlice && cur->kind != TypeKind::Buf) ||
                            !cur->elem) {
                            temp_drops_.resize(temp_mark);
                            set_error("SliceSet on non-mut_slice/buf variable: " + node.var_name);
                            return false;
                        }
                        const TelosType& elem_ty = *cur->elem;
                        llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                        if (elem_mem_ty == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        llvm::Value* slice_val = nullptr;
                        if (is_mut_ref) {
                            llvm::StructType* bty = lower_buf_type(elem_ty);
                            llvm::Value* buf_ptr = tag(builder_.CreateLoad(
                                llvm::PointerType::getUnqual(ctx_),
                                slot->alloca,
                                node.var_name + ".ptr"));
                            slice_val = tag(builder_.CreateLoad(bty, buf_ptr, node.var_name + ".buf"));
                        } else {
                            slice_val = tag(builder_.CreateLoad(
                                slot->llvm_type, slot->alloca, node.var_name + ".load"));
                        }
                        llvm::Value* data_ptr =
                            tag(builder_.CreateExtractValue(slice_val, {0}, "mut_slice.data"));
                        llvm::Value* idx64 = iv.val;
                        if (unwrap_own(iv.type).kind == TypeKind::I32) {
                            idx64 = tag(builder_.CreateSExt(
                                iv.val, llvm::Type::getInt64Ty(ctx_), "idx.sext"));
                        }
                        // Z3 proved 0 <= idx64 < len -> zero runtime bounds check!
                        llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                            elem_mem_ty, data_ptr, idx64, "mut_slice_ptr"));
                        if (type_needs_drop(elem_ty)) {
                            emit_drop_value(elem_ptr, elem_ty, cur_fn, 0);
                        }
                        tag(builder_.CreateStore(to_mem_value(vv.val, elem_ty), elem_ptr));
                        flush_temp_drops(temp_mark, cur_fn);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::If>) {
                        const size_t temp_mark = temp_drops_.size();
                        TypedValue cond = lower_expr(node.cond, cur_fn, scopes, depth + 1);
                        if (cond.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        flush_temp_drops(temp_mark, cur_fn);
                        llvm::BasicBlock* then_bb =
                            llvm::BasicBlock::Create(ctx_, "if.then", cur_fn);
                        llvm::BasicBlock* else_bb =
                            llvm::BasicBlock::Create(ctx_, "if.else", cur_fn);
                        llvm::BasicBlock* merge_bb = llvm::BasicBlock::Create(ctx_, "if.end");

                        tag(builder_.CreateCondBr(cond.val, then_bb, else_bb));

                        builder_.SetInsertPoint(then_bb);
                        scopes.emplace_back();
                        const size_t then_depth = scopes.size() - 1;
                        if (!lower_stmt_list(node.then_body,
                                             stmt_path + ".then_body",
                                             cur_fn,
                                             fn_md,
                                             scopes,
                                             depth + 1)) {
                            emit_scope_drops(then_depth, cur_fn, /*pop_slots=*/true);
                            scopes.pop_back();
                            delete merge_bb;
                            return false;
                        }
                        emit_scope_drops(then_depth, cur_fn, /*pop_slots=*/true);
                        scopes.pop_back();
                        const bool then_falls =
                            (builder_.GetInsertBlock()->getTerminator() == nullptr);
                        if (then_falls) {
                            tag(builder_.CreateBr(merge_bb));
                        }

                        builder_.SetInsertPoint(else_bb);
                        scopes.emplace_back();
                        const size_t else_depth = scopes.size() - 1;
                        if (!lower_stmt_list(node.else_body,
                                             stmt_path + ".else_body",
                                             cur_fn,
                                             fn_md,
                                             scopes,
                                             depth + 1)) {
                            emit_scope_drops(else_depth, cur_fn, /*pop_slots=*/true);
                            scopes.pop_back();
                            if (!merge_bb->use_empty()) {
                                merge_bb->insertInto(cur_fn);
                            } else {
                                delete merge_bb;
                            }
                            return false;
                        }
                        emit_scope_drops(else_depth, cur_fn, /*pop_slots=*/true);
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
                            const size_t temp_mark = temp_drops_.size();
                            TypedValue cond = lower_expr(node.cond, cur_fn, scopes, depth + 1);
                            if (cond.val == nullptr) {
                                temp_drops_.resize(temp_mark);
                                return false;
                            }
                            flush_temp_drops(temp_mark, cur_fn);
                            tag(builder_.CreateCondBr(cond.val, body_bb, end_bb));
                        }

                        builder_.SetInsertPoint(body_bb);
                        scopes.emplace_back();
                        const size_t body_depth = scopes.size() - 1;
                        if (!lower_stmt_list(node.body,
                                             stmt_path + ".body",
                                             cur_fn,
                                             fn_md,
                                             scopes,
                                             depth + 1)) {
                            emit_scope_drops(body_depth, cur_fn, /*pop_slots=*/true);
                            scopes.pop_back();
                            return false;
                        }
                        emit_scope_drops(body_depth, cur_fn, /*pop_slots=*/true);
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
                        const size_t temp_mark = temp_drops_.size();
                        TypedValue sv = lower_expr(
                            node.scrutinee, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (sv.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        const TelosType& sc_ty = unwrap_own(sv.type);
                        llvm::Type* sc_llvm_ty = sv.val->getType();

                        llvm::AllocaInst* sc_alloca =
                            create_entry_alloca(cur_fn, sc_llvm_ty, "match.scrutinee");
                        tag(builder_.CreateStore(sv.val, sc_alloca));
                        flush_temp_drops(temp_mark, cur_fn);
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
                            const size_t arm_depth = scopes.size() - 1;
                            if (arm.bind_name.has_value() && info.payload_type.has_value()) {
                                llvm::Type* p_mem_ty = lower_mem_type(*info.payload_type);
                                if (p_mem_ty == nullptr) {
                                    emit_scope_drops(arm_depth, cur_fn, /*pop_slots=*/true);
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
                                    p_mem_ty, payload_ptr, *arm.bind_name + ".val"));
                                llvm::AllocaInst* bind_alloca =
                                    create_entry_alloca(cur_fn, p_mem_ty, *arm.bind_name);
                                tag(builder_.CreateStore(payload_val, bind_alloca));
                                llvm::AllocaInst* live_flag = register_drop_slot(
                                    *arm.bind_name,
                                    *info.payload_type,
                                    bind_alloca,
                                    cur_fn,
                                    arm_depth,
                                    /*initially_live=*/true);
                                scopes.back()[*arm.bind_name] =
                                    VarSlot{bind_alloca, p_mem_ty, *info.payload_type, live_flag};
                            } else if (!arm.bind_name.has_value() && info.payload_type.has_value() &&
                                       type_needs_drop(*info.payload_type)) {
                                llvm::Value* payload_ptr = tag(builder_.CreateStructGEP(
                                    sc_llvm_ty, sc_alloca, 1, "match.unbound.payload.ptr"));
                                emit_drop_value(payload_ptr, *info.payload_type, cur_fn, 0);
                            }

                            if (!lower_stmt_list(arm.body,
                                                 stmt_path + ".arms[" + std::to_string(k) + "].body",
                                                 cur_fn,
                                                 fn_md,
                                                 scopes,
                                                 depth + 1)) {
                                emit_scope_drops(arm_depth, cur_fn, /*pop_slots=*/true);
                                scopes.pop_back();
                                if (!merge_bb->use_empty()) {
                                    merge_bb->insertInto(cur_fn);
                                } else {
                                    delete merge_bb;
                                }
                                return false;
                            }
                            emit_scope_drops(arm_depth, cur_fn, /*pop_slots=*/true);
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
                            const size_t temp_mark = temp_drops_.size();
                            TypedValue rv = lower_expr(
                                *node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                            if (rv.val == nullptr) {
                                temp_drops_.resize(temp_mark);
                                return false;
                            }
                            flush_temp_drops(temp_mark, cur_fn);
                            emit_return_cleanup(cur_fn, scopes.size());
                            return emit_abi_return(rv.val, cur_fn);
                        }
                        emit_return_cleanup(cur_fn, scopes.size());
                        tag(builder_.CreateRetVoid());
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                        const size_t temp_mark = temp_drops_.size();
                        SyncTarget tgt = lower_atomic_ptr(node.target, cur_fn, scopes, depth + 1);
                        if (tgt.ptr == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        TypedValue vv =
                            lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                        if (vv.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        llvm::Type* mem_ty = lower_mem_type(tgt.elem_type);
                        if (mem_ty == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        const uint64_t sz = std::max<uint64_t>(
                            1u, llvm_mod_->getDataLayout().getTypeAllocSize(mem_ty));
                        llvm::StoreInst* st = builder_.CreateStore(
                            to_mem_value(vv.val, tgt.elem_type), tgt.ptr);
                        st->setAtomic(to_llvm_ordering(node.order));
                        st->setAlignment(llvm::Align(sz));
                        tag(st);
                        flush_temp_drops(temp_mark, cur_fn);
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                        if (!require_x86_64_linux("WithLock")) {
                            return false;
                        }
                        const size_t temp_mark = temp_drops_.size();
                        SyncTarget tgt =
                            lower_mutex_ptr(node.mutex_expr, cur_fn, scopes, depth + 1);
                        if (tgt.ptr == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        llvm::StructType* mty = lower_mutex_type(tgt.elem_type);
                        if (mty == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        tag(builder_.CreateCall(
                            get_or_declare_pthread_mutex_op("pthread_mutex_lock"), {tgt.ptr}));

                        scopes.emplace_back();
                        const size_t lock_depth = scopes.size() - 1;
                        active_unlocks_.push_back(ActiveUnlock{tgt.ptr, lock_depth});

                        llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                        llvm::Value* data_ptr =
                            tag(builder_.CreateStructGEP(mty, tgt.ptr, 1, "lock_data"));
                        llvm::AllocaInst* guard_alloca =
                            create_entry_alloca(cur_fn, ptr_ty, node.guard_name);
                        tag(builder_.CreateStore(data_ptr, guard_alloca));
                        scopes.back()[node.guard_name] = VarSlot{
                            guard_alloca,
                            ptr_ty,
                            TelosType::make_mut_ref(tgt.elem_type),
                            nullptr};

                        const bool body_ok = lower_stmt_list(
                            node.body, stmt_path + ".body", cur_fn, fn_md, scopes, depth + 1);
                        emit_scope_drops(lock_depth, cur_fn, /*pop_slots=*/true);
                        scopes.pop_back();
                        active_unlocks_.pop_back();
                        if (!body_ok) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        if (builder_.GetInsertBlock()->getTerminator() == nullptr) {
                            tag(builder_.CreateCall(
                                get_or_declare_pthread_mutex_op("pthread_mutex_unlock"),
                                {tgt.ptr}));
                            flush_temp_drops(temp_mark, cur_fn);
                        } else {
                            temp_drops_.resize(temp_mark);
                        }
                        return true;
                    } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                        const size_t temp_mark = temp_drops_.size();
                        TypedValue v =
                            lower_expr(node.expr, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                        if (v.val == nullptr) {
                            temp_drops_.resize(temp_mark);
                            return false;
                        }
                        flush_temp_drops(temp_mark, cur_fn);
                        return true;
                    } else {
                        set_error("Unsupported v0.4 statement in LLVM lowering");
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
            const FnAbi& abi = callee_abi_.at(fn_decl.id);
            const std::string fn_path = "$.functions[" + std::to_string(i) + "]";

            cur_fn_id_ = fn_decl.id;
            cur_fn_abi_ = &abi;
            cur_fn_overflow_proved_ = overflow_proved_fn_ids_.contains(fn_decl.id);
            cur_sret_arg_ = nullptr;
            drop_stack_.clear();
            temp_drops_.clear();
            active_unlocks_.clear();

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
                if (pabi.kind == AbiKind::Direct) {
                    tag(builder_.CreateStore(to_mem_value(&(*arg_it), p.type), alloca));
                } else if (pabi.kind == AbiKind::DirectSlice) {
                    tag(builder_.CreateStore(&(*arg_it), alloca));
                } else {
                    llvm::Value* unpacked =
                        unpack_value_from_abi(&(*arg_it), pabi, fn, p.name + ".arg");
                    tag(builder_.CreateStore(unpacked, alloca));
                }
                llvm::AllocaInst* live_flag = register_drop_slot(
                    p.name, p.type, alloca, fn, 0, /*initially_live=*/true);
                scopes.back()[p.name] = VarSlot{alloca, pabi.mem_ty, p.type, live_flag};
            }

            if (!lower_stmt_list(fn_decl.body, fn_path + ".body", fn, fn_md, scopes, 1)) {
                drop_stack_.clear();
                temp_drops_.clear();
                active_unlocks_.clear();
                return false;
            }

            if (builder_.GetInsertBlock()->getTerminator() == nullptr) {
                if (fn_decl.ret_type.kind == TypeKind::Void) {
                    emit_scope_drops(0, fn, /*pop_slots=*/true);
                    tag(builder_.CreateRetVoid());
                } else {
                    drop_stack_.clear();
                    temp_drops_.clear();
                    active_unlocks_.clear();
                    set_error("Non-void function '" + fn_decl.name +
                              "' reached end of body without terminator");
                    return false;
                }
            }
            drop_stack_.clear();
            temp_drops_.clear();
            active_unlocks_.clear();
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
            case TypeKind::U32:
                return llvm::ConstantInt::get(
                    llvm::Type::getInt32Ty(ctx_),
                    static_cast<uint64_t>(cv->u32_val),
                    /*isSigned=*/false);
            case TypeKind::U64:
                return llvm::ConstantInt::get(
                    llvm::Type::getInt64Ty(ctx_),
                    cv->u64_val,
                    /*isSigned=*/false);
            case TypeKind::F32:
                return llvm::ConstantFP::get(ctx_, llvm::APFloat(cv->f32_val));
            case TypeKind::F64:
                return llvm::ConstantFP::get(ctx_, llvm::APFloat(cv->f64_val));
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
                case TypeKind::U32:
                case TypeKind::U64:
                    thunk_ret_ty = llvm::Type::getInt64Ty(ctx_);
                    break;
                case TypeKind::F32:
                    thunk_ret_ty = llvm::Type::getFloatTy(ctx_);
                    break;
                case TypeKind::F64:
                    thunk_ret_ty = llvm::Type::getDoubleTy(ctx_);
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
                llvm::CallInst* call_val = builder_.CreateCall(target_fn, arg_vals);
                for (unsigned j = 0; j < target_decl.params.size(); ++j) {
                    if (needs_zext_abi(unwrap_own(target_decl.params[j].type).kind)) {
                        call_val->addParamAttr(j, llvm::Attribute::ZExt);
                    }
                }
                builder_.CreateRet(llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0));
            } else {
                llvm::CallInst* call_val = builder_.CreateCall(target_fn, arg_vals, "res");
                for (unsigned j = 0; j < target_decl.params.size(); ++j) {
                    if (needs_zext_abi(unwrap_own(target_decl.params[j].type).kind)) {
                        call_val->addParamAttr(j, llvm::Attribute::ZExt);
                    }
                }
                if (needs_zext_abi(unwrap_own(target_decl.ret_type).kind)) {
                    call_val->addRetAttr(llvm::Attribute::ZExt);
                }
                switch (target_decl.ret_type.kind) {
                    case TypeKind::Bool:
                    case TypeKind::U8:
                    case TypeKind::U32:
                        builder_.CreateRet(builder_.CreateZExt(
                            call_val, llvm::Type::getInt64Ty(ctx_), "res.zext"));
                        break;
                    case TypeKind::I32:
                        builder_.CreateRet(builder_.CreateSExt(
                            call_val, llvm::Type::getInt64Ty(ctx_), "res.sext"));
                        break;
                    case TypeKind::I64:
                    case TypeKind::U64:
                    case TypeKind::F32:
                    case TypeKind::F64:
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
    std::string target_triple_;
    bool is_x86_64_sysv_ = false;
    bool is_x86_64_linux_ = false;

    std::unordered_map<std::string, const StructDecl*> struct_decls_;
    std::unordered_map<std::string, const EnumDecl*> enum_decls_;
    std::unordered_map<std::string, llvm::StructType*> struct_types_;
    std::unordered_map<std::string, llvm::StructType*> enum_types_;
    std::unordered_map<std::string, llvm::StructType*> result_types_;
    std::unordered_map<std::string, llvm::StructType*> slice_types_;
    std::unordered_map<std::string, llvm::StructType*> mutex_types_;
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
            const_cast<char*>("-pthread"),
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
        case TypeKind::U32:
        case TypeKind::U64:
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
        case TypeKind::U32: {
            auto fn_ptr = addr.toPtr<uint32_t (*)()>();
            exit_val = static_cast<int64_t>(fn_ptr());
            break;
        }
        case TypeKind::U64: {
            auto fn_ptr = addr.toPtr<uint64_t (*)()>();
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
    return codegen_detail::emit_c_header_for_module(verified.module());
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
        } else if (target_fn.ret_type.kind == TypeKind::F32) {
            auto fn_ptr = addr.toPtr<float (*)()>();
            val.f32_val = fn_ptr();
        } else if (target_fn.ret_type.kind == TypeKind::F64) {
            auto fn_ptr = addr.toPtr<double (*)()>();
            val.f64_val = fn_ptr();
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
                case TypeKind::U32:
                    val.u32_val = static_cast<uint32_t>(static_cast<uint64_t>(raw) & 0xFFFFFFFFULL);
                    break;
                case TypeKind::U64:
                    val.u64_val = static_cast<uint64_t>(raw);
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
            case TypeKind::U32:
                observed_expr = Expr::make_u32(observed.u32_val);
                break;
            case TypeKind::U64:
                observed_expr = Expr::make_u64(observed.u64_val);
                break;
            case TypeKind::F32:
                observed_expr = Expr::make_f32(observed.f32_val);
                break;
            case TypeKind::F64:
                observed_expr = Expr::make_f64(observed.f64_val);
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

MutationAuditReport TelosLlvmBackend::audit_mutations_jit(const VerifiedTelosModule& verified,
                                                          const MutationAuditOptions& opts,
                                                          const CodegenOptions& cg_opts) {
    StaticMutationStageResult stage_a = TelosMutator::analyze_static(verified.module(), opts);
    MutationAuditReport report = std::move(stage_a.partial_report);
    const bool static_ok = report.ok;

    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(verified.module().functions.size());
    for (const auto& fn : verified.module().functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    auto push_jit_error = [&](const std::string& json_path, const std::string& message,
                              const std::string& actual) {
        dendron::synth::RepairDiagnostic diag;
        diag.stage = dendron::synth::SynthStage::FormalProof;
        diag.error_code = dendron::ErrorCode::DomainValidationFailed;
        diag.code = "JitExecutionError";
        diag.json_path = json_path;
        diag.message = message;
        diag.expected = "successful JIT mutant execution";
        diag.actual = actual;
        report.diagnostics.push_back(std::move(diag));
    };

    std::vector<ThunkSpec> orig_thunks;
    std::vector<size_t> orig_thunk_rec_indices;
    std::vector<bool> rec_impure_skipped;
    bool jit_infra_error = false;

    for (const auto& candidate : stage_a.contract_survivors) {
        if (!candidate.verified_mutant.has_value()) {
            continue;
        }
        const VerifiedTelosModule& mutant_verified = *candidate.verified_mutant;

        const auto fn_it = fn_by_id.find(candidate.function_id);
        const FuncDecl* target_fn = (fn_it != fn_by_id.end()) ? fn_it->second : nullptr;

        // Guard impure (Io/Ffi/Thread/Lock) functions: never execute mutated bodies with host
        // I/O, FFI, thread-spawning, or lock side effects in-process via LLJIT.
        const bool is_impure =
            target_fn != nullptr &&
            ((target_fn->effects &
              (EffectBits::Io | EffectBits::Ffi | EffectBits::Thread | EffectBits::Lock)) != 0u);
        if (is_impure) {
            ++report.survived_ambiguities;
            SpecAmbiguityRecord rec;
            rec.mutant_id = candidate.mutant_id;
            rec.function_id = candidate.function_id;
            rec.json_path = candidate.json_path;
            rec.operator_name = candidate.operator_name;
            rec.original_sexpr = candidate.original_sexpr;
            rec.mutated_sexpr = candidate.mutated_sexpr;
            rec.distinguishing_args_json = candidate.distinguishing_args_json;
            report.spec_ambiguities.push_back(std::move(rec));
            rec_impure_skipped.push_back(true);
            continue;
        }

        // Collect all targeting tests and batch test thunks + optional witness thunk into ONE
        // single-pass LLJIT invocation per mutant (no redundant module-wide coverage audit).
        std::vector<const TestDecl*> target_tests;
        for (const auto& t : mutant_verified.module().tests) {
            if (t.target_fn_id == candidate.function_id) {
                target_tests.push_back(&t);
            }
        }

        std::vector<ThunkSpec> mut_thunks;
        mut_thunks.reserve(target_tests.size() + (candidate.has_distinguishing_witness ? 1u : 0u));
        for (size_t k = 0; k < target_tests.size(); ++k) {
            mut_thunks.push_back(ThunkSpec{
                "__telos_mut_test_" + std::to_string(k),
                candidate.function_id,
                target_tests[k]->args,
            });
        }
        if (candidate.has_distinguishing_witness) {
            mut_thunks.push_back(ThunkSpec{
                "__telos_mut_witness",
                candidate.function_id,
                candidate.distinguishing_args,
            });
        }

        ThunkBatchResult mut_batch;
        if (!mut_thunks.empty()) {
            mut_batch = execute_thunks_jit(mutant_verified, mut_thunks, cg_opts);
            if (!mut_batch.ok || mut_batch.values.size() != mut_thunks.size()) {
                jit_infra_error = true;
                push_jit_error(
                    candidate.json_path,
                    "Failed to execute JIT thunks on mutant '" + candidate.mutant_id +
                        "': " + mut_batch.error,
                    mut_batch.error);
                continue;
            }
        }

        // Check if any targeting test killed the mutant.
        std::string killing_test_id;
        for (size_t k = 0; k < target_tests.size(); ++k) {
            const TestDecl& test = *target_tests[k];
            const ConcreteValue& actual = mut_batch.values[k];
            bool passed = false;
            if (target_fn != nullptr) {
                if (target_fn->ret_type.kind == TypeKind::Void) {
                    passed = !test.expected_ret.has_value();
                } else if (test.expected_ret.has_value()) {
                    const auto expected =
                        eval_test_literal_concrete(*test.expected_ret, target_fn->ret_type);
                    if (expected.has_value()) {
                        passed = concrete_values_equal(actual, *expected);
                    }
                }
            }
            if (!passed) {
                killing_test_id = test.id;
                break;
            }
        }

        if (!killing_test_id.empty()) {
            ++report.killed_by_test;
            ContractWeaknessRecord cw;
            cw.mutant_id = candidate.mutant_id;
            cw.function_id = candidate.function_id;
            cw.json_path = candidate.json_path;
            cw.operator_name = candidate.operator_name;
            cw.original_sexpr = candidate.original_sexpr;
            cw.mutated_sexpr = candidate.mutated_sexpr;
            cw.killed_by_test_id = std::move(killing_test_id);
            report.contract_weaknesses.push_back(std::move(cw));
            continue;
        }

        // Survived both Z3 contracts and test suite -> SpecAmbiguity!
        ++report.survived_ambiguities;
        SpecAmbiguityRecord rec;
        rec.mutant_id = candidate.mutant_id;
        rec.function_id = candidate.function_id;
        rec.json_path = candidate.json_path;
        rec.operator_name = candidate.operator_name;
        rec.original_sexpr = candidate.original_sexpr;
        rec.mutated_sexpr = candidate.mutated_sexpr;
        rec.distinguishing_args_json = candidate.distinguishing_args_json;

        const size_t rec_idx = report.spec_ambiguities.size();
        if (candidate.has_distinguishing_witness) {
            rec.mutant_output = format_concrete_value(mut_batch.values[target_tests.size()]);
            orig_thunks.push_back(ThunkSpec{
                "__telos_mut_orig_witness_" + std::to_string(orig_thunks.size()),
                candidate.function_id,
                candidate.distinguishing_args,
            });
            orig_thunk_rec_indices.push_back(rec_idx);
        }

        report.spec_ambiguities.push_back(std::move(rec));
        rec_impure_skipped.push_back(false);
    }

    if (!orig_thunks.empty()) {
        const ThunkBatchResult orig_batch = execute_thunks_jit(verified, orig_thunks, cg_opts);
        if (!orig_batch.ok || orig_batch.values.size() != orig_thunk_rec_indices.size()) {
            jit_infra_error = true;
            push_jit_error(
                "$",
                "Failed to execute original witness JIT thunks during mutation audit: " +
                    orig_batch.error,
                orig_batch.error);
        } else {
            for (size_t i = 0; i < orig_thunk_rec_indices.size(); ++i) {
                report.spec_ambiguities[orig_thunk_rec_indices[i]].orig_output =
                    format_concrete_value(orig_batch.values[i]);
            }
        }
    }

    for (size_t i = 0; i < report.spec_ambiguities.size(); ++i) {
        const auto& rec = report.spec_ambiguities[i];
        const bool impure_skipped = (i < rec_impure_skipped.size()) && rec_impure_skipped[i];

        dendron::synth::RepairDiagnostic diag;
        diag.stage = dendron::synth::SynthStage::FormalProof;
        diag.error_code = dendron::ErrorCode::DomainValidationFailed;
        diag.code = "SpecAmbiguity";
        diag.json_path = rec.json_path;
        diag.message = "Mutant '" + rec.mutant_id + "' (" + rec.operator_name + ": " +
                       rec.original_sexpr + " -> " + rec.mutated_sexpr +
                       ") survived Z3 contracts";
        if (impure_skipped) {
            diag.message +=
                " (in-process JIT test/witness execution skipped for impure Io/Ffi/Thread/Lock function '" +
                rec.function_id + "')";
        } else {
            diag.message += " and test suite for function '" + rec.function_id + "'";
        }
        if (!rec.distinguishing_args_json.empty()) {
            diag.message += " on input " + rec.distinguishing_args_json;
            if (!rec.orig_output.empty() || !rec.mutant_output.empty()) {
                diag.message +=
                    " (orig=" + rec.orig_output + ", mutant=" + rec.mutant_output + ")";
            }
        }
        diag.expected = "contract or test kills mutant";
        diag.actual = rec.mutated_sexpr;
        diag.witness_json = rec.distinguishing_args_json;
        report.diagnostics.push_back(std::move(diag));
    }

    const size_t non_equiv = report.total_mutants - report.equivalent_mutants;
    report.mutation_score_pct =
        (non_equiv == 0)
            ? 100.0
            : (100.0 * static_cast<double>(report.killed_by_contract + report.killed_by_test) /
               static_cast<double>(non_equiv));
    report.ok =
        static_ok && !jit_infra_error && !(opts.fail_on_ambiguity && report.survived_ambiguities > 0);
    return report;
}

}  // namespace telos
