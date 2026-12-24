#include "llvm_codegen_internal.hpp"

#include <llvm/IR/Attributes.h>
#include <llvm/IR/BasicBlock.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/IR/MDBuilder.h>
#include <llvm/IR/Metadata.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Type.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/TargetParser/Triple.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos::codegen_detail {

namespace {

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
                } else if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                     std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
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
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
                if (node.offset) collect_callees_in_expr(*node.offset, out);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
                if (node.start) collect_callees_in_expr(*node.start, out);
                if (node.len) collect_callees_in_expr(*node.len, out);
            } else if constexpr (std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                if (node.operand) collect_callees_in_expr(*node.operand, out);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                if (node.len) collect_callees_in_expr(*node.len, out);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                if (node.cap) collect_callees_in_expr(*node.cap, out);
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                if (node.len) collect_callees_in_expr(*node.len, out);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                if (node.arena) collect_callees_in_expr(*node.arena, out);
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
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                out.insert(node.callee_id);
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                if (node.operand) collect_callees_in_expr(*node.operand, out);
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee) collect_callees_in_expr(*node.callee, out);
                for (const auto& arg : node.args) {
                    collect_callees_in_expr(arg, out);
                }
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                if (node.condvar) collect_callees_in_expr(*node.condvar, out);
                if (node.mutex) collect_callees_in_expr(*node.mutex, out);
                if (node.timeout_ns) collect_callees_in_expr(*node.timeout_ns, out);
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                if (node.init) collect_callees_in_expr(*node.init, out);
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                if (node.value) collect_callees_in_expr(*node.value, out);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                if (node.value) collect_callees_in_expr(*node.value, out);
                if (node.drop_fn) collect_callees_in_expr(*node.drop_fn, out);
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> ||
                                 std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount> ||
                                 std::is_same_v<T, Expr::ArcIntoRaw>) {
                if (node.arc) collect_callees_in_expr(*node.arc, out);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> ||
                                 std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                 std::is_same_v<T, Expr::ArcCloneRaw>) {
                if (node.raw) collect_callees_in_expr(*node.raw, out);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> ||
                                 std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                if (node.vec) collect_callees_in_expr(*node.vec, out);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                if (node.vec) collect_callees_in_expr(*node.vec, out);
                if (node.value) collect_callees_in_expr(*node.value, out);
            } else if constexpr (std::is_same_v<T, Expr::VecGet> ||
                                 std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> ||
                                 std::is_same_v<T, Expr::VecRemove>) {
                if (node.vec) collect_callees_in_expr(*node.vec, out);
                if (node.index) collect_callees_in_expr(*node.index, out);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                if (node.target) collect_callees_in_expr(*node.target, out);
                if (node.delta) collect_callees_in_expr(*node.delta, out);
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                if (node.target) collect_callees_in_expr(*node.target, out);
                if (node.value) collect_callees_in_expr(*node.value, out);
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                if (node.operand) collect_callees_in_expr(*node.operand, out);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> ||
                                 std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                if (node.ptr) collect_callees_in_expr(*node.ptr, out);
                if (node.len) collect_callees_in_expr(*node.len, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                if (node.align) collect_callees_in_expr(*node.align, out);
                if (node.size) collect_callees_in_expr(*node.size, out);
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                if (node.operand) collect_callees_in_expr(*node.operand, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                if (node.a) collect_callees_in_expr(*node.a, out);
                if (node.b) collect_callees_in_expr(*node.b, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
                if (node.needle) collect_callees_in_expr(*node.needle, out);
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (node.vec) collect_callees_in_expr(*node.vec, out);
                if (node.additional) collect_callees_in_expr(*node.additional, out);
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (node.vec) collect_callees_in_expr(*node.vec, out);
                if (node.src) collect_callees_in_expr(*node.src, out);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                if (node.slice) collect_callees_in_expr(*node.slice, out);
                if (node.offset) collect_callees_in_expr(*node.offset, out);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (node.ptr) collect_callees_in_expr(*node.ptr, out);
                if (node.byte_offset) collect_callees_in_expr(*node.byte_offset, out);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> || std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (node.ptr) collect_callees_in_expr(*node.ptr, out);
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
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    collect_callees_in_expr(node.offset, out);
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    collect_callees_in_expr(node.dst, out);
                    collect_callees_in_expr(node.dst_ofs, out);
                    collect_callees_in_expr(node.src, out);
                    collect_callees_in_expr(node.src_ofs, out);
                    collect_callees_in_expr(node.len, out);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    collect_callees_in_expr(node.target, out);
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    collect_callees_in_expr(node.mutex_expr, out);
                    collect_callees_in_stmts(node.body, out);
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    collect_callees_in_expr(node.rwlock_expr, out);
                    collect_callees_in_stmts(node.body, out);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    collect_callees_in_expr(node.condvar, out);
                    collect_callees_in_expr(node.mutex, out);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    collect_callees_in_expr(node.condvar, out);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    collect_callees_in_expr(node.scrutinee, out);
                    for (const auto& arm : node.arms) {
                        collect_callees_in_stmts(arm.body, out);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    collect_callees_in_expr(node.vec, out);
                    collect_callees_in_expr(node.index, out);
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    collect_callees_in_expr(node.vec, out);
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    collect_callees_in_expr(node.ptr, out);
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    collect_callees_in_expr(node.dst, out);
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    collect_callees_in_expr(node.vec, out);
                    collect_callees_in_expr(node.new_len, out);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe> || std::is_same_v<T, Stmt::SliceStoreU16>) {
                    collect_callees_in_expr(node.offset, out);
                    collect_callees_in_expr(node.value, out);
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    collect_callees_in_expr(node.ns, out);
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    collect_callees_in_expr(node.ptr, out);
                    collect_callees_in_expr(node.value, out);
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
        case TypeKind::CondVar:
        case TypeKind::RwLock:
        case TypeKind::Arc:
            return true;
        case TypeKind::Own:
        case TypeKind::Box:
        case TypeKind::Buf:
        case TypeKind::Vec:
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
            if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                          std::is_same_v<T, Expr::CondVarNew> ||
                          std::is_same_v<T, Expr::CondVarWaitTimeout> ||
                          std::is_same_v<T, Expr::RwLockNew> ||
                          std::is_same_v<T, Expr::ArcNew> ||
                          std::is_same_v<T, Expr::ArcNewWithDrop> ||
                          std::is_same_v<T, Expr::ArcClone> ||
                          std::is_same_v<T, Expr::ArcDeref> ||
                          std::is_same_v<T, Expr::ArcStrongCount> ||
                          std::is_same_v<T, Expr::ArcIntoRaw> ||
                          std::is_same_v<T, Expr::ArcFromRaw> ||
                          std::is_same_v<T, Expr::ArcBorrowRaw> ||
                          std::is_same_v<T, Expr::ArcCloneRaw> ||
                          std::is_same_v<T, Expr::CallIndirect> ||
                          std::is_same_v<T, Expr::ClockMonotonicNs> ||
                          std::is_same_v<T, Expr::ClockRealtimeNs> ||
                          std::is_same_v<T, Expr::OsErrnoGet> ||
                          std::is_same_v<T, Expr::CpuCount> ||
                          std::is_same_v<T, Expr::AlignedAllocBytes>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Unary> ||
                                 std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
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
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return (node.slice && expr_touches_mutex(*node.slice, structs, enums)) ||
                       (node.offset && expr_touches_mutex(*node.offset, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice && expr_touches_mutex(*node.slice, structs, enums)) ||
                       (node.start && expr_touches_mutex(*node.start, structs, enums)) ||
                       (node.len && expr_touches_mutex(*node.len, structs, enums));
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
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                return (node.target && expr_touches_mutex(*node.target, structs, enums)) ||
                       (node.delta && expr_touches_mutex(*node.delta, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                return (node.target && expr_touches_mutex(*node.target, structs, enums)) ||
                       (node.value && expr_touches_mutex(*node.value, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                return type_contains_mutex(node.elem_type, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> ||
                                 std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                return node.vec && expr_touches_mutex(*node.vec, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                return (node.vec && expr_touches_mutex(*node.vec, structs, enums)) ||
                       (node.value && expr_touches_mutex(*node.value, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::VecGet> ||
                                 std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> ||
                                 std::is_same_v<T, Expr::VecRemove>) {
                return (node.vec && expr_touches_mutex(*node.vec, structs, enums)) ||
                       (node.index && expr_touches_mutex(*node.index, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                return node.operand && expr_touches_mutex(*node.operand, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> ||
                                 std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                return (node.ptr && expr_touches_mutex(*node.ptr, structs, enums)) ||
                       (node.len && expr_touches_mutex(*node.len, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                return node.slice && expr_touches_mutex(*node.slice, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                return node.operand && expr_touches_mutex(*node.operand, structs, enums);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                return (node.a && expr_touches_mutex(*node.a, structs, enums)) ||
                       (node.b && expr_touches_mutex(*node.b, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                return (node.slice && expr_touches_mutex(*node.slice, structs, enums)) ||
                       (node.needle && expr_touches_mutex(*node.needle, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                return (node.vec && expr_touches_mutex(*node.vec, structs, enums)) ||
                       (node.additional && expr_touches_mutex(*node.additional, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                return (node.vec && expr_touches_mutex(*node.vec, structs, enums)) ||
                       (node.src && expr_touches_mutex(*node.src, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                return (node.slice && expr_touches_mutex(*node.slice, structs, enums)) ||
                       (node.offset && expr_touches_mutex(*node.offset, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                return (node.ptr && expr_touches_mutex(*node.ptr, structs, enums)) ||
                       (node.byte_offset && expr_touches_mutex(*node.byte_offset, structs, enums));
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr> || std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                return node.ptr && expr_touches_mutex(*node.ptr, structs, enums);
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
                if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                              std::is_same_v<T, Stmt::WithReadLock> ||
                              std::is_same_v<T, Stmt::WithWriteLock> ||
                              std::is_same_v<T, Stmt::CondVarWait> ||
                              std::is_same_v<T, Stmt::CondVarNotify>) {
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
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    return expr_touches_mutex(node.offset, structs, enums) ||
                           expr_touches_mutex(node.value, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    return expr_touches_mutex(node.dst, structs, enums) ||
                           expr_touches_mutex(node.dst_ofs, structs, enums) ||
                           expr_touches_mutex(node.src, structs, enums) ||
                           expr_touches_mutex(node.src_ofs, structs, enums) ||
                           expr_touches_mutex(node.len, structs, enums);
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
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    return expr_touches_mutex(node.vec, structs, enums) ||
                           expr_touches_mutex(node.index, structs, enums) ||
                           expr_touches_mutex(node.value, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    return expr_touches_mutex(node.vec, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet> ||
                                     std::is_same_v<T, Stmt::ThreadYield> ||
                                     std::is_same_v<T, Stmt::ThreadSleepNs> ||
                                     std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    return expr_touches_mutex(node.dst, structs, enums) ||
                           expr_touches_mutex(node.value, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    return expr_touches_mutex(node.vec, structs, enums) ||
                           expr_touches_mutex(node.new_len, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe> ||
                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                    return expr_touches_mutex(node.offset, structs, enums) ||
                           expr_touches_mutex(node.value, structs, enums);
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    return expr_touches_mutex(node.ptr, structs, enums) ||
                           expr_touches_mutex(node.value, structs, enums);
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

std::string sanitize_for_private_symbol(std::string_view s) {
    std::string out;
    out.reserve(s.size());
    for (unsigned char c : s) {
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

std::string mangle_private_module_func_name(std::string_view module_name,
                                            std::string_view fn_id) {
    const std::string san_mod = sanitize_for_private_symbol(module_name);
    const std::string san_id = sanitize_for_private_symbol(fn_id);
    std::string out = "__telos_priv_";
    out.append(std::to_string(san_mod.size()));
    out.push_back('_');
    out.append(san_mod);
    out.push_back('_');
    out.append(std::to_string(san_id.size()));
    out.push_back('_');
    out.append(san_id);
    return out;
}

}  // namespace

CallGraphFacts compute_module_call_graph_facts(
    const TelosModule& mod,
    const std::unordered_map<std::string, const StructDecl*>& structs,
    const std::unordered_map<std::string, const EnumDecl*>& enums,
    const std::unordered_set<std::string>& loops_proved_fn_ids,
    const ImportedSymbolTable* imports,
    const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints) {
    CallGraphFacts facts;
    std::unordered_set<std::string> extern_ids;
    extern_ids.reserve(mod.externs.size());
    for (const auto& ext : mod.externs) {
        extern_ids.insert(ext.id);
    }

    auto imported_pure_terminating = [&](const std::string& owner_mod,
                                         const std::string& fn_id) -> bool {
        if (import_hints == nullptr) {
            return false;
        }
        const auto it = import_hints->find(owner_mod);
        if (it == import_hints->end()) {
            return false;
        }
        return it->second.pure_terminating_fn_ids.contains(fn_id);
    };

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
            if (cur.find("::") != std::string::npos) {
                if (imports == nullptr) {
                    reaches_extern = true;
                    reaches_unproved_while = true;
                    return;
                }
                const ImportedFuncView* imp_fn = imports->find_func(cur);
                if (imp_fn == nullptr) {
                    reaches_extern = true;
                    reaches_unproved_while = true;
                    return;
                }
                if (imp_fn->effects != EffectBits::Pure) {
                    reaches_extern = true;
                }
                if (type_contains_interior_mutability(imp_fn->ret_type, structs, enums) ||
                    type_contains_mutex(imp_fn->ret_type, structs, enums)) {
                    reaches_mutex = true;
                }
                for (const auto& p : imp_fn->params) {
                    if (type_contains_interior_mutability(p.type, structs, enums) ||
                        type_contains_mutex(p.type, structs, enums)) {
                        reaches_mutex = true;
                    }
                }
                // Strict fail-closed check: only trust an imported callee as pure & terminating
                // when its defining module proved it pure_terminating (acyclic, no externs,
                // no unproved loops, no mutex construction/drop).
                if (!imported_pure_terminating(imp_fn->owner_module, imp_fn->id)) {
                    reaches_extern = true;
                    reaches_unproved_while = true;
                }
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
            facts.cyclic_fn_ids.insert(fn.id);
        }
        if (reaches_extern) {
            facts.calls_extern_fn_ids.insert(fn.id);
        }
        if (reaches_unproved_while) {
            facts.reaches_unproved_while_fn_ids.insert(fn.id);
        }
        if (reaches_mutex) {
            facts.touches_mutex_fn_ids.insert(fn.id);
        }
    }
    return facts;
}

bool ModuleLowerer::is_imported_fn_pure_terminating(const std::string& owner_module,
                                                    const std::string& fn_id) const {
    if (import_hints_ == nullptr) {
        return false;
    }
    const auto it = import_hints_->find(owner_module);
    if (it == import_hints_->end()) {
        return false;
    }
    return it->second.pure_terminating_fn_ids.contains(fn_id);
}

bool ModuleLowerer::claim_llvm_symbol(const std::string& llvm_sym_name,
                                      const std::string& owner_key,
                                      bool& already_declared_out) {
    already_declared_out = false;
    if (const auto it = claimed_llvm_symbols_.find(llvm_sym_name);
        it != claimed_llvm_symbols_.end()) {
        if (it->second == owner_key) {
            already_declared_out = true;
            return true;
        }
        set_error("LLVM symbol name collision on '" + llvm_sym_name + "' between '" +
                  it->second + "' and '" + owner_key + "'");
        return false;
    }
    if (llvm_mod_->getNamedValue(llvm_sym_name) != nullptr) {
        set_error("LLVM symbol name collision: '" + llvm_sym_name +
                  "' already exists in LLVM module while declaring '" + owner_key + "'");
        return false;
    }
    claimed_llvm_symbols_.emplace(llvm_sym_name, owner_key);
    return true;
}

ModuleLowerer::ModuleLowerer(
    const VerifiedTelosModule& verified,
    llvm::LLVMContext& ctx,
    const std::string& target_triple,
    const std::string& cpu,
    const llvm::DataLayout& data_layout,
    bool emit_node_metadata,
    std::optional<std::string_view> force_external_fn_id,
    std::span<const ThunkSpec> thunks,
    const ImportedSymbolTable* imports,
    const std::unordered_map<std::string, ImportedModuleProofHints>* import_hints,
    bool multimodule_mode)
    : verified_(verified),
      mod_ir_(verified.module()),
      imports_(imports),
      import_hints_(import_hints),
      multimodule_mode_(multimodule_mode),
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

    struct_decls_.reserve(mod_ir_.structs.size() +
                          (imports_ != nullptr ? imports_->canonical_structs.size() * 2 : 0));
    for (const auto& sd : mod_ir_.structs) {
        struct_decls_.emplace(sd.name, &sd);
    }
    enum_decls_.reserve(mod_ir_.enums.size() +
                        (imports_ != nullptr ? imports_->canonical_enums.size() * 2 : 0));
    for (const auto& ed : mod_ir_.enums) {
        enum_decls_.emplace(ed.name, &ed);
    }
    if (imports_ != nullptr) {
        for (const auto& [canon_key, sd] : imports_->canonical_structs) {
            struct_decls_.emplace(canon_key, &sd);
        }
        for (const auto& [canon_key, ed] : imports_->canonical_enums) {
            enum_decls_.emplace(canon_key, &ed);
        }
        for (const auto& [alias, view] : imports_->modules_by_alias) {
            for (const auto& sd : view.structs) {
                const std::string canon_key = view.module_name + "::" + sd.name;
                const std::string alias_key = alias + "::" + sd.name;
                const auto cit = imports_->canonical_structs.find(canon_key);
                const StructDecl* decl_ptr =
                    (cit != imports_->canonical_structs.end()) ? &cit->second : &sd;
                struct_decls_.emplace(alias_key, decl_ptr);
                struct_alias_to_canon_.emplace(alias_key, canon_key);
            }
            for (const auto& ed : view.enums) {
                const std::string canon_key = view.module_name + "::" + ed.name;
                const std::string alias_key = alias + "::" + ed.name;
                const auto cit = imports_->canonical_enums.find(canon_key);
                const EnumDecl* decl_ptr =
                    (cit != imports_->canonical_enums.end()) ? &cit->second : &ed;
                enum_decls_.emplace(alias_key, decl_ptr);
                enum_alias_to_canon_.emplace(alias_key, canon_key);
            }
        }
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

    CallGraphFacts cg_facts = compute_module_call_graph_facts(
        mod_ir_,
        struct_decls_,
        enum_decls_,
        loops_proved_fn_ids_,
        imports_,
        import_hints_);
    cyclic_fn_ids_ = std::move(cg_facts.cyclic_fn_ids);
    calls_extern_fn_ids_ = std::move(cg_facts.calls_extern_fn_ids);
    reaches_unproved_while_fn_ids_ = std::move(cg_facts.reaches_unproved_while_fn_ids);
    touches_mutex_fn_ids_ = std::move(cg_facts.touches_mutex_fn_ids);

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

ModuleLowerer::LowerResult ModuleLowerer::run() {
    LowerResult res;
    if (!lower_declared_types() || !declare_externs() || !declare_functions() ||
        !declare_globals() || !lower_function_bodies() || !emit_test_thunks()) {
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

llvm::MDNode* ModuleLowerer::make_node_md(insight::NodeId nid) {
    if (!emit_node_metadata_) {
        return nullptr;
    }
    auto* c = llvm::ConstantAsMetadata::get(
        llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), static_cast<uint64_t>(nid)));
    return llvm::MDNode::get(ctx_, {c});
}

llvm::MDNode* ModuleLowerer::md_for_path(const std::string& json_path, llvm::MDNode* fallback) {
    if (!emit_node_metadata_) {
        return nullptr;
    }
    if (auto it = json_path_to_node_id_.find(json_path); it != json_path_to_node_id_.end()) {
        return make_node_md(it->second);
    }
    return fallback;
}

llvm::AllocaInst* ModuleLowerer::create_entry_alloca(llvm::Function* fn,
                                      llvm::Type* ty,
                                      const std::string& name) {
    llvm::IRBuilder<> tmp_builder(&fn->getEntryBlock(), fn->getEntryBlock().begin());
    llvm::AllocaInst* ai = tmp_builder.CreateAlloca(ty, nullptr, name);
    return tag(ai);
}

bool ModuleLowerer::declare_globals() {
    const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
    const bool multi = is_multimodule_mode();
    for (const auto& g : mod_ir_.globals) {
        const std::string llvm_name =
            multi ? mangle_module_global_name(mod_ir_.module_name, g.name)
                  : ("__telos_global_" + g.name);
        bool already = false;
        if (!claim_llvm_symbol(llvm_name, "global::" + mod_ir_.module_name + "::" + g.id, already) ||
            already) {
            if (already) {
                set_error("Duplicate local global LLVM symbol '" + llvm_name + "'");
            }
            return false;
        }
        const auto linkage = (multi && g.visibility == Visibility::Public)
                                 ? llvm::GlobalValue::ExternalLinkage
                                 : llvm::GlobalValue::InternalLinkage;
        if (g.type.kind == TypeKind::CondVar) {
            llvm::ArrayType* cv_ty = lower_condvar_type();
            if (cv_ty == nullptr) {
                return false;
            }
            llvm::Constant* zero_cv = llvm::ConstantAggregateZero::get(cv_ty);
            auto* gv = new llvm::GlobalVariable(
                *llvm_mod_,
                cv_ty,
                /*isConstant=*/false,
                linkage,
                zero_cv,
                llvm_name);
            gv->setAlignment(llvm::Align(8));
            global_ptrs_.emplace(g.name, GlobalSlot{gv, cv_ty, g.type});
            continue;
        }
        if (!g.type.elem) {
            set_error("Global '" + g.name + "' missing element type");
            return false;
        }
        const TelosType& inner_ty = *g.type.elem;
        llvm::Constant* init_mem = lower_const_init(g.init, inner_ty);
        if (init_mem == nullptr) {
            return false;
        }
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
                linkage,
                gv_init,
                llvm_name);
            const uint64_t align_bytes = std::max<uint64_t>(
                {8u, dl.getABITypeAlign(mty).value(), effective_type_align(inner_ty)});
            gv->setAlignment(llvm::Align(align_bytes));
            global_ptrs_.emplace(g.name, GlobalSlot{gv, mty, g.type});
        } else if (g.type.kind == TypeKind::RwLock) {
            llvm::StructType* rty = lower_rwlock_type(inner_ty);
            if (rty == nullptr) {
                return false;
            }
            llvm::Type* rw_arr_ty = llvm::ArrayType::get(llvm::Type::getInt64Ty(ctx_), 7);
            llvm::Constant* zero_rw = llvm::ConstantAggregateZero::get(rw_arr_ty);
            llvm::Constant* gv_init = llvm::ConstantStruct::get(rty, {zero_rw, init_mem});
            auto* gv = new llvm::GlobalVariable(
                *llvm_mod_,
                rty,
                /*isConstant=*/false,
                linkage,
                gv_init,
                llvm_name);
            const uint64_t align_bytes = std::max<uint64_t>(
                {8u, dl.getABITypeAlign(rty).value(), effective_type_align(inner_ty)});
            gv->setAlignment(llvm::Align(align_bytes));
            global_ptrs_.emplace(g.name, GlobalSlot{gv, rty, g.type});
        } else if (g.type.kind == TypeKind::Atomic) {
            llvm::Type* aty = lower_mem_type(inner_ty);
            if (aty == nullptr) {
                return false;
            }
            auto* gv = new llvm::GlobalVariable(
                *llvm_mod_,
                aty,
                /*isConstant=*/false,
                linkage,
                init_mem,
                llvm_name);
            const uint64_t sz = std::max<uint64_t>(1u, dl.getTypeAllocSize(aty));
            gv->setAlignment(llvm::Align(sz));
            global_ptrs_.emplace(g.name, GlobalSlot{gv, aty, g.type});
        } else {
            set_error("Global '" + g.name + "' must have Mutex<T>, RwLock<T>, CondVar, or Atomic<T> type");
            return false;
        }
    }

    if (imports_ != nullptr) {
        std::vector<std::string> aliases;
        aliases.reserve(imports_->modules_by_alias.size());
        for (const auto& [alias, _] : imports_->modules_by_alias) {
            aliases.push_back(alias);
        }
        std::sort(aliases.begin(), aliases.end());

        for (const auto& alias : aliases) {
            const ImportedModuleView& view = imports_->modules_by_alias.at(alias);
            for (const auto& g : view.globals) {
                if (g.visibility != Visibility::Public) {
                    continue;
                }
                if (g.type.kind != TypeKind::CondVar && !g.type.elem) {
                    set_error("Imported global '" + alias + "::" + g.name + "' missing element type");
                    return false;
                }
                const std::string llvm_name =
                    !g.linkage_name.empty()
                        ? g.linkage_name
                        : mangle_module_global_name(view.module_name, g.name);

                llvm::Type* gv_ty = nullptr;
                uint64_t align_bytes = 8u;
                if (g.type.kind == TypeKind::CondVar) {
                    llvm::ArrayType* cv_ty = lower_condvar_type();
                    if (cv_ty == nullptr) {
                        return false;
                    }
                    gv_ty = cv_ty;
                    align_bytes = 8u;
                } else if (g.type.kind == TypeKind::Mutex) {
                    const TelosType& inner_ty = *g.type.elem;
                    llvm::StructType* mty = lower_mutex_type(inner_ty);
                    if (mty == nullptr) {
                        return false;
                    }
                    gv_ty = mty;
                    align_bytes = std::max<uint64_t>(
                        {8u, dl.getABITypeAlign(mty).value(), effective_type_align(inner_ty)});
                } else if (g.type.kind == TypeKind::RwLock) {
                    const TelosType& inner_ty = *g.type.elem;
                    llvm::StructType* rty = lower_rwlock_type(inner_ty);
                    if (rty == nullptr) {
                        return false;
                    }
                    gv_ty = rty;
                    align_bytes = std::max<uint64_t>(
                        {8u, dl.getABITypeAlign(rty).value(), effective_type_align(inner_ty)});
                } else if (g.type.kind == TypeKind::Atomic) {
                    const TelosType& inner_ty = *g.type.elem;
                    llvm::Type* aty = lower_mem_type(inner_ty);
                    if (aty == nullptr) {
                        return false;
                    }
                    gv_ty = aty;
                    align_bytes = std::max<uint64_t>(1u, dl.getTypeAllocSize(aty));
                } else {
                    set_error("Imported global '" + alias + "::" + g.name +
                              "' must have Mutex<T>, RwLock<T>, CondVar, or Atomic<T> type");
                    return false;
                }

                bool already = false;
                if (!claim_llvm_symbol(
                        llvm_name, "global::" + view.module_name + "::" + g.id, already)) {
                    return false;
                }
                llvm::GlobalVariable* gv = nullptr;
                if (already) {
                    gv = llvm_mod_->getNamedGlobal(llvm_name);
                    if (gv == nullptr) {
                        set_error("Internal error: claimed global '" + llvm_name + "' missing");
                        return false;
                    }
                } else {
                    gv = new llvm::GlobalVariable(
                        *llvm_mod_,
                        gv_ty,
                        /*isConstant=*/false,
                        llvm::GlobalValue::ExternalLinkage,
                        /*Initializer=*/nullptr,
                        llvm_name);
                    gv->setAlignment(llvm::Align(align_bytes));
                }
                const GlobalSlot slot{gv, gv_ty, g.type};
                if (!g.name.empty()) {
                    global_ptrs_.emplace(alias + "::" + g.name, slot);
                }
                if (!g.id.empty() && g.id != g.name) {
                    global_ptrs_.emplace(alias + "::" + g.id, slot);
                }
            }
        }
    }
    return true;
}

bool ModuleLowerer::declare_externs() {
    for (const auto& ext : mod_ir_.externs) {
        auto abi_opt =
            compute_fn_abi(ext.params, ext.ret_type, /*is_c_abi_boundary=*/true, ext.c_name);
        if (!abi_opt.has_value()) {
            return false;
        }
        const FnAbi& abi = *abi_opt;
        bool already = false;
        if (!claim_llvm_symbol(ext.c_name, "extern::" + ext.id, already) || already) {
            if (already) {
                set_error("Duplicate extern LLVM symbol '" + ext.c_name + "'");
            }
            return false;
        }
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

bool ModuleLowerer::declare_functions() {
    const bool multi = is_multimodule_mode();
    llvm_functions_.resize(mod_ir_.functions.size(), nullptr);
    for (size_t i = 0; i < mod_ir_.functions.size(); ++i) {
        const auto& fn_decl = mod_ir_.functions[i];
        const bool is_c_boundary =
            multi
                ? (fn_decl.export_c ||
                   (fn_decl.name == "main" && fn_decl.visibility == Visibility::Public))
                : (fn_decl.export_c || fn_decl.name == "main");
        auto abi_opt =
            compute_fn_abi(fn_decl.params, fn_decl.ret_type, is_c_boundary, fn_decl.name);
        if (!abi_opt.has_value()) {
            return false;
        }
        const FnAbi& abi = *abi_opt;

        llvm::Function::LinkageTypes linkage = llvm::Function::InternalLinkage;
        std::string llvm_sym_name;
        if (!multi) {
            // Preserve exact v1..v4 naming & linkage for M1 Clang-18 Hello World parity!
            const bool is_external =
                is_c_boundary ||
                (force_external_fn_id_.has_value() && fn_decl.id == *force_external_fn_id_);
            linkage = is_external ? llvm::Function::ExternalLinkage
                                  : llvm::Function::InternalLinkage;
            llvm_sym_name = is_external ? fn_decl.name : ("__telos_internal_" + fn_decl.id);
        } else {
            const bool forced_ext =
                force_external_fn_id_.has_value() && fn_decl.id == *force_external_fn_id_;
            if (is_c_boundary) {
                linkage = llvm::Function::ExternalLinkage;
                llvm_sym_name = fn_decl.name;
            } else if (fn_decl.visibility == Visibility::Public) {
                linkage = llvm::Function::ExternalLinkage;
                llvm_sym_name =
                    mangle_module_func_name(mod_ir_.module_name, fn_decl.name, /*export_c=*/false);
            } else {
                linkage = forced_ext ? llvm::Function::ExternalLinkage
                                     : llvm::Function::InternalLinkage;
                llvm_sym_name =
                    mangle_private_module_func_name(mod_ir_.module_name, fn_decl.id);
            }
        }

        bool already = false;
        if (!claim_llvm_symbol(
                llvm_sym_name, "fn::" + mod_ir_.module_name + "::" + fn_decl.id, already) ||
            already) {
            if (already) {
                set_error("Duplicate local function LLVM symbol '" + llvm_sym_name + "'");
            }
            return false;
        }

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
                bool has_mut_or_drop =
                    type_contains_mutable_or_drop(fn_decl.ret_type, struct_decls_, enum_decls_);
                for (size_t pi = 0; !has_mut_or_drop && pi < fn_decl.params.size(); ++pi) {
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

    // Declare external LLVM functions for imported Public FuncDecls with propagated proof attrs
    if (imports_ != nullptr) {
        std::vector<std::string> aliases;
        aliases.reserve(imports_->modules_by_alias.size());
        for (const auto& [alias, _] : imports_->modules_by_alias) {
            aliases.push_back(alias);
        }
        std::sort(aliases.begin(), aliases.end());

        for (const auto& alias : aliases) {
            const ImportedModuleView& view = imports_->modules_by_alias.at(alias);
            for (const auto& fn_view : view.functions) {
                if (fn_view.visibility != Visibility::Public) {
                    continue;
                }
                const bool is_c_boundary =
                    fn_view.export_c ||
                    (fn_view.name == "main" && fn_view.visibility == Visibility::Public);
                auto abi_opt =
                    compute_fn_abi(fn_view.params, fn_view.ret_type, is_c_boundary, fn_view.name);
                if (!abi_opt.has_value()) {
                    return false;
                }
                const FnAbi& abi = *abi_opt;
                const std::string llvm_sym_name =
                    is_c_boundary
                        ? fn_view.name
                        : (!fn_view.linkage_name.empty()
                               ? fn_view.linkage_name
                               : mangle_module_func_name(
                                     view.module_name, fn_view.name, /*export_c=*/false));

                bool already = false;
                if (!claim_llvm_symbol(
                        llvm_sym_name, "fn::" + view.module_name + "::" + fn_view.id, already)) {
                    return false;
                }

                llvm::Function* fn = nullptr;
                if (already) {
                    fn = llvm_mod_->getFunction(llvm_sym_name);
                    if (fn == nullptr) {
                        set_error("Internal error: claimed imported function '" + llvm_sym_name +
                                  "' missing");
                        return false;
                    }
                } else {
                    auto* fty = make_llvm_fn_type(abi);
                    fn = llvm::Function::Create(
                        fty, llvm::Function::ExternalLinkage, llvm_sym_name, llvm_mod_.get());
                    fn->addFnAttr(llvm::Attribute::NoUnwind);
                    fn->addFnAttr("target-cpu", cpu_);
                    attach_abi_param_ret_attrs(fn, abi, /*is_extern=*/false);

                    bool has_interior_mut =
                        type_contains_interior_mutability(
                            fn_view.ret_type, struct_decls_, enum_decls_) ||
                        type_contains_mutex(fn_view.ret_type, struct_decls_, enum_decls_);
                    if (!has_interior_mut) {
                        for (const auto& p : fn_view.params) {
                            if (type_contains_interior_mutability(
                                    p.type, struct_decls_, enum_decls_) ||
                                type_contains_mutex(p.type, struct_decls_, enum_decls_)) {
                                has_interior_mut = true;
                                break;
                            }
                        }
                    }

                    // Strict sound gate: only attach willreturn/memory(none)/memory(read) when
                    // defining module explicitly proved the function pure_terminating!
                    const bool is_pure_proved =
                        (fn_view.effects == EffectBits::Pure) &&
                        !has_interior_mut &&
                        is_imported_fn_pure_terminating(view.module_name, fn_view.id);

                    if (is_pure_proved) {
                        fn->addFnAttr(llvm::Attribute::WillReturn);
                        if (abi.ret.kind != AbiKind::SRet) {
                            bool touches_arg_mem = false;
                            bool has_mut_or_drop = type_contains_mutable_or_drop(
                                fn_view.ret_type, struct_decls_, enum_decls_);
                            for (size_t pi = 0; !has_mut_or_drop && pi < fn_view.params.size();
                                 ++pi) {
                                if (type_contains_mutable_or_drop(
                                        fn_view.params[pi].type, struct_decls_, enum_decls_)) {
                                    has_mut_or_drop = true;
                                    break;
                                }
                                if (abi.params[pi].kind == AbiKind::ByVal ||
                                    type_contains_pointer(
                                        fn_view.params[pi].type, struct_decls_, enum_decls_)) {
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
                }

                const std::string qid = alias + "::" + fn_view.id;
                callee_map_[qid] = fn;
                callee_abi_.emplace(qid, std::move(*abi_opt));
            }
        }
    }
    return true;
}

llvm::GlobalVariable* ModuleLowerer::intern_string_literal(const std::string& val) {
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

llvm::Function* ModuleLowerer::get_or_declare_malloc() {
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

llvm::Function* ModuleLowerer::get_or_declare_posix_memalign() {
    if (auto* existing = llvm_mod_->getFunction("posix_memalign")) {
        return existing;
    }
    llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    auto* fty = llvm::FunctionType::get(i32_ty, {ptr_ty, i64_ty, i64_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "posix_memalign", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_free() {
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

llvm::Function* ModuleLowerer::get_or_declare_realloc() {
    if (auto* existing = llvm_mod_->getFunction("realloc")) {
        return existing;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
    auto* fty = llvm::FunctionType::get(ptr_ty, {ptr_ty, i64_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "realloc", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_memmove() {
    if (auto* existing = llvm_mod_->getFunction("memmove")) {
        return existing;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
    auto* fty = llvm::FunctionType::get(ptr_ty, {ptr_ty, ptr_ty, i64_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "memmove", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_strlen() {
    if (auto* existing = llvm_mod_->getFunction("strlen")) {
        return existing;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
    auto* fty = llvm::FunctionType::get(i64_ty, {ptr_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "strlen", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_memcmp() {
    if (auto* existing = llvm_mod_->getFunction("memcmp")) {
        return existing;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
    auto* fty = llvm::FunctionType::get(i32_ty, {ptr_ty, ptr_ty, i64_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "memcmp", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_memchr() {
    if (auto* existing = llvm_mod_->getFunction("memchr")) {
        return existing;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
    auto* fty = llvm::FunctionType::get(ptr_ty, {ptr_ty, i32_ty, i64_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "memchr", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_nanosleep() {
    if (auto* existing = llvm_mod_->getFunction("nanosleep")) {
        return existing;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
    auto* fty = llvm::FunctionType::get(i32_ty, {ptr_ty, ptr_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "nanosleep", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_errno_location() {
    if (auto* existing = llvm_mod_->getFunction("__errno_location")) {
        return existing;
    }
    auto* fty = llvm::FunctionType::get(
        llvm::PointerType::getUnqual(ctx_), {}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "__errno_location", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_sched_yield() {
    if (auto* existing = llvm_mod_->getFunction("sched_yield")) {
        return existing;
    }
    auto* fty = llvm::FunctionType::get(
        llvm::Type::getInt32Ty(ctx_), {}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "sched_yield", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_sysconf() {
    if (auto* existing = llvm_mod_->getFunction("sysconf")) {
        return existing;
    }
    auto* fty = llvm::FunctionType::get(
        llvm::Type::getInt64Ty(ctx_), {llvm::Type::getInt32Ty(ctx_)}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "sysconf", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_pthread_mutex_op(const char* name) {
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

llvm::Function* ModuleLowerer::get_or_declare_pthread_cond_wait() {
    if (auto* existing = llvm_mod_->getFunction("pthread_cond_wait")) {
        return existing;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    auto* fty = llvm::FunctionType::get(
        llvm::Type::getInt32Ty(ctx_), {ptr_ty, ptr_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "pthread_cond_wait", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_pthread_cond_timedwait() {
    if (auto* existing = llvm_mod_->getFunction("pthread_cond_timedwait")) {
        return existing;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    auto* fty = llvm::FunctionType::get(
        llvm::Type::getInt32Ty(ctx_), {ptr_ty, ptr_ty, ptr_ty}, /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "pthread_cond_timedwait", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_clock_gettime() {
    if (auto* existing = llvm_mod_->getFunction("clock_gettime")) {
        return existing;
    }
    auto* fty = llvm::FunctionType::get(
        llvm::Type::getInt32Ty(ctx_),
        {llvm::Type::getInt32Ty(ctx_), llvm::PointerType::getUnqual(ctx_)},
        /*isVarArg=*/false);
    auto* fn = llvm::Function::Create(
        fty, llvm::Function::ExternalLinkage, "clock_gettime", llvm_mod_.get());
    fn->addFnAttr(llvm::Attribute::NoUnwind);
    fn->addFnAttr("target-cpu", cpu_);
    return fn;
}

llvm::Function* ModuleLowerer::get_or_declare_pthread_create() {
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

llvm::Function* ModuleLowerer::get_or_declare_pthread_join() {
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

bool ModuleLowerer::type_needs_drop(const TelosType& t) const {
    std::unordered_set<std::string> visited;
    return type_needs_drop_impl(t, struct_decls_, enum_decls_, visited);
}

llvm::Function* ModuleLowerer::get_or_emit_drop_fn(const TelosType& ty) {
    const TelosType& u = unwrap_own(ty);
    const std::string key = mangle_type_injective(canonicalize_type(u));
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

void ModuleLowerer::emit_drop_value(llvm::Value* val_ptr,
                     const TelosType& ty,
                     llvm::Function* cur_fn,
                     uint32_t depth) {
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

void ModuleLowerer::emit_drop_value_inline(llvm::Value* val_ptr,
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
        case TypeKind::Vec: {
            if (!u.elem) {
                return;
            }
            llvm::StructType* vty = lower_vec_type(*u.elem);
            llvm::Value* data_field =
                tag(builder_.CreateStructGEP(vty, val_ptr, 0, "drop.vec.data.ptr"));
            llvm::Value* data_ptr =
                tag(builder_.CreateLoad(ptr_ty, data_field, "drop.vec.data"));
            llvm::Value* nonnull = tag(builder_.CreateICmpNE(
                data_ptr, llvm::ConstantPointerNull::get(ptr_ty), "drop.vec.nonnull"));
            llvm::BasicBlock* free_bb =
                llvm::BasicBlock::Create(ctx_, "drop.vec.free", cur_fn);
            llvm::BasicBlock* done_bb =
                llvm::BasicBlock::Create(ctx_, "drop.vec.done", cur_fn);
            tag(builder_.CreateCondBr(nonnull, free_bb, done_bb));

            builder_.SetInsertPoint(free_bb);
            if (type_needs_drop(*u.elem)) {
                llvm::Type* elem_mem_ty = lower_mem_type(*u.elem);
                if (elem_mem_ty != nullptr) {
                    llvm::Value* len_field =
                        tag(builder_.CreateStructGEP(vty, val_ptr, 1, "drop.vec.len.ptr"));
                    llvm::Value* len_val =
                        tag(builder_.CreateLoad(i64_ty, len_field, "drop.vec.len"));
                    llvm::AllocaInst* idx_alloca =
                        create_entry_alloca(cur_fn, i64_ty, "drop.vec.idx");
                    tag(builder_.CreateStore(llvm::ConstantInt::get(i64_ty, 0), idx_alloca));

                    llvm::BasicBlock* loop_cond =
                        llvm::BasicBlock::Create(ctx_, "drop.vec.cond", cur_fn);
                    llvm::BasicBlock* loop_body =
                        llvm::BasicBlock::Create(ctx_, "drop.vec.body", cur_fn);
                    llvm::BasicBlock* loop_end =
                        llvm::BasicBlock::Create(ctx_, "drop.vec.end", cur_fn);
                    tag(builder_.CreateBr(loop_cond));

                    builder_.SetInsertPoint(loop_cond);
                    llvm::Value* cur_i =
                        tag(builder_.CreateLoad(i64_ty, idx_alloca, "drop.vec.i"));
                    llvm::Value* cmp =
                        tag(builder_.CreateICmpSLT(cur_i, len_val, "drop.vec.cmp"));
                    tag(builder_.CreateCondBr(cmp, loop_body, loop_end));

                    builder_.SetInsertPoint(loop_body);
                    llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                        elem_mem_ty, data_ptr, cur_i, "drop.vec.elem.ptr"));
                    emit_drop_value(elem_ptr, *u.elem, cur_fn, depth + 1);
                    llvm::Value* next_i = tag(builder_.CreateAdd(
                        cur_i, llvm::ConstantInt::get(i64_ty, 1), "drop.vec.next"));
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
        case TypeKind::Arena: {
            llvm::StructType* aty = lower_arena_type();
            llvm::Value* base_field =
                tag(builder_.CreateStructGEP(aty, val_ptr, 0, "drop.arena.base.ptr"));
            llvm::Value* base_ptr =
                tag(builder_.CreateLoad(ptr_ty, base_field, "drop.arena.base"));
            llvm::Value* nonnull = tag(builder_.CreateICmpNE(
                base_ptr, llvm::ConstantPointerNull::get(ptr_ty), "drop.arena.nonnull"));
            llvm::BasicBlock* free_bb =
                llvm::BasicBlock::Create(ctx_, "drop.arena.free", cur_fn);
            llvm::BasicBlock* done_bb =
                llvm::BasicBlock::Create(ctx_, "drop.arena.done", cur_fn);
            tag(builder_.CreateCondBr(nonnull, free_bb, done_bb));

            builder_.SetInsertPoint(free_bb);
            tag(builder_.CreateCall(get_or_declare_free(), {base_ptr}));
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
                    const unsigned llvm_idx = struct_field_llvm_index(u.name, i);
                    llvm::Value* fptr = tag(builder_.CreateStructGEP(
                        sty, val_ptr, llvm_idx,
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
        case TypeKind::RwLock: {
            if (!u.elem || !require_x86_64_linux("RwLock<T> drop")) {
                return;
            }
            llvm::StructType* rty = lower_rwlock_type(*u.elem);
            if (rty == nullptr) {
                return;
            }
            if (type_needs_drop(*u.elem)) {
                llvm::Value* payload_ptr =
                    tag(builder_.CreateStructGEP(rty, val_ptr, 1, "drop.rwlock.payload"));
                emit_drop_value(payload_ptr, *u.elem, cur_fn, depth + 1);
            }
            tag(builder_.CreateCall(
                get_or_declare_pthread_mutex_op("pthread_rwlock_destroy"), {val_ptr}));
            return;
        }
        case TypeKind::Arc: {
            llvm::Value* ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, val_ptr, "drop.arc.ctrl"));
            llvm::Value* nonnull = tag(builder_.CreateICmpNE(
                ctrl_ptr, llvm::ConstantPointerNull::get(ptr_ty), "drop.arc.nonnull"));
            llvm::BasicBlock* dec_bb =
                llvm::BasicBlock::Create(ctx_, "drop.arc.dec", cur_fn);
            llvm::BasicBlock* free_bb =
                llvm::BasicBlock::Create(ctx_, "drop.arc.free", cur_fn);
            llvm::BasicBlock* done_bb =
                llvm::BasicBlock::Create(ctx_, "drop.arc.done", cur_fn);
            tag(builder_.CreateCondBr(nonnull, dec_bb, done_bb));

            builder_.SetInsertPoint(dec_bb);
            llvm::AtomicRMWInst* prev = builder_.CreateAtomicRMW(
                llvm::AtomicRMWInst::Sub,
                ctrl_ptr,
                llvm::ConstantInt::get(i64_ty, 1),
                llvm::Align(8),
                llvm::AtomicOrdering::Release);
            prev->setName("drop.arc.prev");
            tag(prev);
            llvm::Value* is_last = tag(builder_.CreateICmpEQ(
                prev, llvm::ConstantInt::get(i64_ty, 1), "drop.arc.is_last"));
            tag(builder_.CreateCondBr(is_last, free_bb, done_bb));

            builder_.SetInsertPoint(free_bb);
            tag(builder_.CreateFence(llvm::AtomicOrdering::Acquire));
            if (u.elem) {
                ArcCtrlLayout layout = lower_arc_ctrl_type(*u.elem);
                if (layout.ctrl_ty != nullptr) {
                    llvm::Value* drop_fn_field = tag(builder_.CreateStructGEP(
                        layout.ctrl_ty, ctrl_ptr, 1, "drop.arc.hook.ptr"));
                    llvm::Value* drop_fn_val =
                        tag(builder_.CreateLoad(ptr_ty, drop_fn_field, "drop.arc.hook"));
                    llvm::Value* has_hook = tag(builder_.CreateICmpNE(
                        drop_fn_val,
                        llvm::ConstantPointerNull::get(ptr_ty),
                        "drop.arc.has_hook"));
                    llvm::BasicBlock* hook_bb =
                        llvm::BasicBlock::Create(ctx_, "drop.arc.hook.call", cur_fn);
                    llvm::BasicBlock* after_hook_bb =
                        llvm::BasicBlock::Create(ctx_, "drop.arc.after_hook", cur_fn);
                    tag(builder_.CreateCondBr(has_hook, hook_bb, after_hook_bb));

                    builder_.SetInsertPoint(hook_bb);
                    llvm::Value* hook_payload_ptr = tag(builder_.CreateStructGEP(
                        layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "drop.arc.hook.payload"));
                    auto* hook_fty = llvm::FunctionType::get(
                        llvm::Type::getVoidTy(ctx_), {ptr_ty}, /*isVarArg=*/false);
                    tag(builder_.CreateCall(hook_fty, drop_fn_val, {hook_payload_ptr}));
                    tag(builder_.CreateBr(after_hook_bb));

                    builder_.SetInsertPoint(after_hook_bb);
                    if (type_needs_drop(*u.elem)) {
                        llvm::Value* payload_ptr = tag(builder_.CreateStructGEP(
                            layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "drop.arc.payload"));
                        emit_drop_value(payload_ptr, *u.elem, cur_fn, depth + 1);
                    }
                }
            }
            tag(builder_.CreateCall(get_or_declare_free(), {ctrl_ptr}));
            tag(builder_.CreateBr(done_bb));

            builder_.SetInsertPoint(done_bb);
            return;
        }
        default:
            return;
    }
}

void ModuleLowerer::emit_drop_slot_ptr(llvm::AllocaInst* val_alloca,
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

void ModuleLowerer::emit_scope_drops(size_t target_depth, llvm::Function* cur_fn, bool pop_slots) {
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
void ModuleLowerer::emit_return_cleanup(llvm::Function* cur_fn, size_t num_scopes) {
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
                const char* fn_name =
                    active_unlocks_[i].unlock_fn != nullptr ? active_unlocks_[i].unlock_fn
                                                            : "pthread_mutex_unlock";
                tag(builder_.CreateCall(
                    get_or_declare_pthread_mutex_op(fn_name),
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

llvm::AllocaInst* ModuleLowerer::register_drop_slot(const std::string& var_name,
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
llvm::AllocaInst* ModuleLowerer::create_entry_zeroed_flag(llvm::Function* fn, const std::string& name) {
    llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
    llvm::IRBuilder<> tmp_builder(&fn->getEntryBlock(), fn->getEntryBlock().begin());
    llvm::AllocaInst* flag = tmp_builder.CreateAlloca(i8_ty, nullptr, name);
    tmp_builder.CreateStore(llvm::ConstantInt::get(i8_ty, 0), flag);
    return tag(flag);
}

// Registers an owned droppable rvalue on the statement-level temporary drop stack when
// `!allow_move` (so it remains addressable for FieldGet/Deref/SliceIndex/BufLen and is
// deterministically dropped at statement end unless partially moved out).
ModuleLowerer::TypedValue ModuleLowerer::finalize_rvalue(llvm::Value* val,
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

void ModuleLowerer::flush_temp_drops(size_t mark, llvm::Function* cur_fn) {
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
void ModuleLowerer::emit_partial_move_cleanup(llvm::Value* leaf_place_ptr,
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

bool ModuleLowerer::find_struct_field(const std::string& struct_name,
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
            field_idx_out = struct_field_llvm_index(struct_name, i);
            field_type_out = fields[i].type;
            return true;
        }
    }
    set_error("Struct '" + struct_name + "' has no field '" + field_name + "'");
    return false;
}

llvm::Value* ModuleLowerer::load_slice_or_buf_value(const TypedValue& sv,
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
    if (cur->kind == TypeKind::StackBuf && cur->elem) {
        elem_out = cur->elem.get();
        llvm::Value* data_ptr = nullptr;
        if (is_ref) {
            data_ptr = sv.val;
        } else if (sv.place_ptr != nullptr) {
            data_ptr = sv.place_ptr;
        } else {
            llvm::Function* cur_fn = builder_.GetInsertBlock()->getParent();
            llvm::Type* arr_ty = lower_mem_type(*cur);
            if (arr_ty == nullptr) {
                return nullptr;
            }
            llvm::AllocaInst* tmp = create_entry_alloca(cur_fn, arr_ty, "stack_buf.tmp");
            const uint64_t eff_al = effective_type_align(*cur);
            if (eff_al > 1) {
                tmp->setAlignment(llvm::Align(eff_al));
            }
            tag(builder_.CreateStore(sv.val, tmp));
            data_ptr = tmp;
        }
        llvm::StructType* sty = lower_slice_type(*elem_out);
        llvm::Value* desc = llvm::PoisonValue::get(sty);
        desc = tag(builder_.CreateInsertValue(desc, data_ptr, {0}, "stack_buf.data"));
        desc = tag(builder_.CreateInsertValue(
            desc,
            llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), cur->array_len),
            {1},
            "stack_buf.len"));
        return desc;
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

bool ModuleLowerer::is_addressable_place_expr(const Expr& e, uint32_t depth) noexcept {
    if (depth > kMaxIrDepth) {
        return false;
    }
    if (std::holds_alternative<Expr::Var>(e.node) ||
        std::holds_alternative<Expr::Borrow>(e.node) ||
        std::holds_alternative<Expr::BorrowMut>(e.node) ||
        std::holds_alternative<Expr::SliceIndex>(e.node) ||
        std::holds_alternative<Expr::ArcDeref>(e.node) ||
        std::holds_alternative<Expr::VecBorrow>(e.node) ||
        std::holds_alternative<Expr::VecBorrowMut>(e.node)) {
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

ModuleLowerer::PlacePtr ModuleLowerer::lower_place_ptr(const Expr& expr,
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
                bp.pointee_type.kind == TypeKind::Box ||
                bp.pointee_type.kind == TypeKind::Arc) &&
               bp.pointee_type.elem) {
            if (bp.pointee_type.kind == TypeKind::Ref ||
                bp.pointee_type.kind == TypeKind::MutRef ||
                bp.pointee_type.kind == TypeKind::Arc) {
                bp.rooted_in_borrow = true;
                bp.owner_alloca = nullptr;
                bp.owner_live_flag = nullptr;
                bp.owner_type = TelosType{};
            }
            if (bp.pointee_type.kind == TypeKind::Arc) {
                llvm::Value* ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, bp.ptr, "place.arc.ctrl"));
                ArcCtrlLayout layout = lower_arc_ctrl_type(*bp.pointee_type.elem);
                if (layout.ctrl_ty == nullptr) {
                    return {};
                }
                bp.ptr = tag(builder_.CreateStructGEP(
                    layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "place.arc.payload"));
            } else if (bp.pointee_type.kind != TypeKind::Own) {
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
        // Borrow / BorrowMut / VecBorrow / VecBorrowMut produce a pointer value directly
        // (not an alloca storing a pointer), so lower_place_ptr already yields the
        // dereferenced pointee address and pointee type.
        if (std::holds_alternative<Expr::Borrow>(dr->operand->node) ||
            std::holds_alternative<Expr::BorrowMut>(dr->operand->node) ||
            std::holds_alternative<Expr::VecBorrow>(dr->operand->node) ||
            std::holds_alternative<Expr::VecBorrowMut>(dr->operand->node)) {
            return lower_place_ptr(*dr->operand, cur_fn, scopes, depth + 1);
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
    if (const auto* ad = std::get_if<Expr::ArcDeref>(&expr.node)) {
        if (!ad->arc) {
            set_error("Null arc operand in ArcDeref place expression");
            return {};
        }
        TypedValue av = lower_expr(*ad->arc, cur_fn, scopes, depth + 1, /*allow_move=*/false);
        if (av.val == nullptr) {
            return {};
        }
        llvm::Value* ctrl_ptr = av.val;
        const TelosType* cur_ty = &av.type;
        while ((cur_ty->kind == TypeKind::Own || cur_ty->kind == TypeKind::Ref ||
                cur_ty->kind == TypeKind::MutRef) && cur_ty->elem) {
            if (cur_ty->kind == TypeKind::Ref || cur_ty->kind == TypeKind::MutRef) {
                ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, ctrl_ptr, "place.arc_ref.ctrl"));
            }
            cur_ty = cur_ty->elem.get();
        }
        if (cur_ty->kind != TypeKind::Arc || !cur_ty->elem) {
            set_error("ArcDeref place expression on non-Arc type: " + type_to_string(av.type));
            return {};
        }
        ArcCtrlLayout layout = lower_arc_ctrl_type(*cur_ty->elem);
        if (layout.ctrl_ty == nullptr) {
            return {};
        }
        llvm::Value* payload_ptr = tag(builder_.CreateStructGEP(
            layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "place.arc_deref.payload"));
        return PlacePtr{
            payload_ptr, *cur_ty->elem, nullptr, nullptr, TelosType{}, /*rooted_in_borrow=*/true};
    }
    if (const auto* abr = std::get_if<Expr::ArcBorrowRaw>(&expr.node)) {
        if (!abr->raw) {
            set_error("Null raw handle in ArcBorrowRaw place expression");
            return {};
        }
        TypedValue rv = lower_expr(*abr->raw, cur_fn, scopes, depth + 1, /*allow_move=*/false);
        if (rv.val == nullptr) {
            return {};
        }
        ArcCtrlLayout layout = lower_arc_ctrl_type(abr->elem_type);
        if (layout.ctrl_ty == nullptr) {
            return {};
        }
        llvm::Value* payload_ptr = tag(builder_.CreateStructGEP(
            layout.ctrl_ty, rv.val, layout.payload_idx, "place.arc_borrow_raw.payload"));
        return PlacePtr{
            payload_ptr, abr->elem_type, nullptr, nullptr, TelosType{}, /*rooted_in_borrow=*/true};
    }
    if (std::holds_alternative<Expr::VecBorrow>(expr.node) ||
        std::holds_alternative<Expr::VecBorrowMut>(expr.node)) {
        const Expr* vec_expr = nullptr;
        const Expr* idx_expr = nullptr;
        if (const auto* vb = std::get_if<Expr::VecBorrow>(&expr.node)) {
            vec_expr = vb->vec.get();
            idx_expr = vb->index.get();
        } else if (const auto* vbm = std::get_if<Expr::VecBorrowMut>(&expr.node)) {
            vec_expr = vbm->vec.get();
            idx_expr = vbm->index.get();
        }
        if (!vec_expr || !idx_expr) {
            set_error("Null operand in VecBorrow place expression");
            return {};
        }
        PlacePtr vp = lower_place_ptr(*vec_expr, cur_fn, scopes, depth + 1);
        if (vp.ptr == nullptr) {
            return {};
        }
        while ((vp.pointee_type.kind == TypeKind::Own ||
                vp.pointee_type.kind == TypeKind::Ref ||
                vp.pointee_type.kind == TypeKind::MutRef ||
                vp.pointee_type.kind == TypeKind::Box ||
                vp.pointee_type.kind == TypeKind::Arc) &&
               vp.pointee_type.elem) {
            if (vp.pointee_type.kind == TypeKind::Arc) {
                llvm::Value* ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "place.vec.arc"));
                ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                if (layout.ctrl_ty == nullptr) return {};
                vp.ptr = tag(builder_.CreateStructGEP(
                    layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "place.vec.arc.payload"));
            } else if (vp.pointee_type.kind != TypeKind::Own) {
                vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "place.vec.deref"));
            }
            vp.pointee_type = *vp.pointee_type.elem;
        }
        if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
            set_error("VecBorrow place expression on non-Vec type: " +
                      type_to_string(vp.pointee_type));
            return {};
        }
        TypedValue iv = lower_expr(*idx_expr, cur_fn, scopes, depth + 1, /*allow_move=*/true);
        if (iv.val == nullptr) {
            return {};
        }
        const TelosType elem_ty = *vp.pointee_type.elem;
        llvm::StructType* vty = lower_vec_type(elem_ty);
        llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
        if (vty == nullptr || elem_mem_ty == nullptr) {
            return {};
        }
        llvm::Value* data_field =
            tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "place.vec.data.ptr"));
        llvm::Value* data_ptr = tag(builder_.CreateLoad(ptr_ty, data_field, "place.vec.data"));
        llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
            elem_mem_ty, data_ptr, iv.val, "place.vec.elem.ptr"));
        return PlacePtr{
            elem_ptr, elem_ty, nullptr, nullptr, TelosType{}, /*rooted_in_borrow=*/true};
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

ModuleLowerer::SyncTarget ModuleLowerer::lower_sync_target_ptr(const Expr& expr,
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
            p.pointee_type.kind == TypeKind::Box ||
            p.pointee_type.kind == TypeKind::Arc) &&
           p.pointee_type.elem) {
        if (p.pointee_type.kind == TypeKind::Arc) {
            llvm::Value* ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, p.ptr, "sync.arc.ctrl"));
            ArcCtrlLayout layout = lower_arc_ctrl_type(*p.pointee_type.elem);
            if (layout.ctrl_ty == nullptr) {
                return {};
            }
            p.ptr = tag(builder_.CreateStructGEP(
                layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "sync.arc.payload"));
        } else if (p.pointee_type.kind != TypeKind::Own) {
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

ModuleLowerer::SyncTarget ModuleLowerer::lower_mutex_ptr(const Expr& expr,
                           llvm::Function* cur_fn,
                           const ScopeStack& scopes,
                           uint32_t depth) {
    return lower_sync_target_ptr(expr, TypeKind::Mutex, "WithLock", cur_fn, scopes, depth);
}

ModuleLowerer::SyncTarget ModuleLowerer::lower_rwlock_ptr(const Expr& expr,
                            llvm::Function* cur_fn,
                            const ScopeStack& scopes,
                            uint32_t depth) {
    return lower_sync_target_ptr(expr, TypeKind::RwLock, "WithRwLock", cur_fn, scopes, depth);
}

llvm::Value* ModuleLowerer::lower_condvar_ptr(const Expr& expr,
                                              llvm::Function* cur_fn,
                                              const ScopeStack& scopes,
                                              uint32_t depth) {
    PlacePtr p = lower_place_ptr(expr, cur_fn, scopes, depth);
    if (p.ptr == nullptr) {
        return nullptr;
    }
    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
    while ((p.pointee_type.kind == TypeKind::Own ||
            p.pointee_type.kind == TypeKind::Ref ||
            p.pointee_type.kind == TypeKind::MutRef ||
            p.pointee_type.kind == TypeKind::Box ||
            p.pointee_type.kind == TypeKind::Arc) &&
           p.pointee_type.elem) {
        if (p.pointee_type.kind == TypeKind::Arc) {
            llvm::Value* ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, p.ptr, "cv.arc.ctrl"));
            ArcCtrlLayout layout = lower_arc_ctrl_type(*p.pointee_type.elem);
            if (layout.ctrl_ty == nullptr) {
                return nullptr;
            }
            p.ptr = tag(builder_.CreateStructGEP(
                layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "cv.arc.payload"));
        } else if (p.pointee_type.kind != TypeKind::Own) {
            p.ptr = tag(builder_.CreateLoad(ptr_ty, p.ptr, "cv.deref"));
        }
        p.pointee_type = *p.pointee_type.elem;
    }
    if (p.pointee_type.kind != TypeKind::CondVar) {
        set_error("CondVar target has unexpected type: " + type_to_string(p.pointee_type));
        return nullptr;
    }
    return p.ptr;
}

ModuleLowerer::SyncTarget ModuleLowerer::lower_atomic_ptr(const Expr& expr,
                            llvm::Function* cur_fn,
                            const ScopeStack& scopes,
                            uint32_t depth) {
    return lower_sync_target_ptr(expr, TypeKind::Atomic, "Atomic", cur_fn, scopes, depth);
}

ModuleLowerer::TypedValue ModuleLowerer::lower_expr(const Expr& expr,
                      llvm::Function* cur_fn,
                      const ScopeStack& scopes,
                      uint32_t depth,
                      bool allow_move) {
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
                if (!allow_move && unwrap_own(slot->telos_type).kind == TypeKind::StackBuf) {
                    // Never load an entire `[N x T]` stack array by value for read-only views.
                    TypedValue tv;
                    tv.val = slot->alloca;
                    tv.type = slot->telos_type;
                    tv.owner_alloca = slot->alloca;
                    tv.owner_live_flag = slot->live_flag;
                    tv.owner_type = slot->telos_type;
                    tv.place_ptr = slot->alloca;
                    tv.is_projected = false;
                    tv.rooted_in_borrow = false;
                    return tv;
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
                    case UnaryOp::BitCtz: {
                        llvm::Function* intr = llvm::Intrinsic::getDeclaration(
                            llvm_mod_.get(), llvm::Intrinsic::cttz, {operand.val->getType()});
                        return {tag(builder_.CreateCall(
                                    intr, {operand.val, llvm::ConstantInt::getFalse(ctx_)}, "cttz")),
                                std::move(operand.type)};
                    }
                    case UnaryOp::BitClz: {
                        llvm::Function* intr = llvm::Intrinsic::getDeclaration(
                            llvm_mod_.get(), llvm::Intrinsic::ctlz, {operand.val->getType()});
                        return {tag(builder_.CreateCall(
                                    intr, {operand.val, llvm::ConstantInt::getFalse(ctx_)}, "ctlz")),
                                std::move(operand.type)};
                    }
                    case UnaryOp::BitPopcnt: {
                        llvm::Function* intr = llvm::Intrinsic::getDeclaration(
                            llvm_mod_.get(), llvm::Intrinsic::ctpop, {operand.val->getType()});
                        return {tag(builder_.CreateCall(intr, {operand.val}, "ctpop")),
                                std::move(operand.type)};
                    }
                    case UnaryOp::BitBswap: {
                        llvm::Function* intr = llvm::Intrinsic::getDeclaration(
                            llvm_mod_.get(), llvm::Intrinsic::bswap, {operand.val->getType()});
                        return {tag(builder_.CreateCall(intr, {operand.val}, "bswap")),
                                std::move(operand.type)};
                    }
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
            } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                if (!node.operand) {
                    set_error("Null operand in BitCast during LLVM lowering");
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
                llvm::Value* res_val = nullptr;
                if (ov.val->getType()->isPointerTy() && dst_ty->isIntegerTy()) {
                    res_val = tag(builder_.CreatePtrToInt(ov.val, dst_ty, "bitcast.p2i"));
                } else if (ov.val->getType()->isIntegerTy() && dst_ty->isPointerTy()) {
                    res_val = tag(builder_.CreateIntToPtr(ov.val, dst_ty, "bitcast.i2p"));
                } else {
                    res_val = tag(builder_.CreateBitCast(ov.val, dst_ty, "bitcast"));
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
                    sret_alloca->setAlignment(abi.ret.align);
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
                const uint64_t eff_al =
                    effective_type_align(TelosType::make_struct(node.type_name));
                if (eff_al > 1) {
                    tmp->setAlignment(llvm::Align(eff_al));
                }
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(sty), tmp));
                for (size_t i = 0; i < node.field_values.size() && i < sd.fields.size(); ++i) {
                    TypedValue fv = lower_expr(
                        node.field_values[i], cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (fv.val == nullptr) {
                        return {};
                    }
                    const unsigned llvm_idx = struct_field_llvm_index(node.type_name, i);
                    llvm::Value* fptr = tag(builder_.CreateStructGEP(
                        sty, tmp, llvm_idx, sd.fields[i].name));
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
                            bp.pointee_type.kind == TypeKind::Box ||
                            bp.pointee_type.kind == TypeKind::Arc) &&
                           bp.pointee_type.elem) {
                        if (bp.pointee_type.kind == TypeKind::Ref ||
                            bp.pointee_type.kind == TypeKind::MutRef ||
                            bp.pointee_type.kind == TypeKind::Arc) {
                            bp.rooted_in_borrow = true;
                            bp.owner_alloca = nullptr;
                            bp.owner_live_flag = nullptr;
                            bp.owner_type = TelosType{};
                        }
                        if (bp.pointee_type.kind == TypeKind::Arc) {
                            llvm::Value* ctrl_ptr =
                                tag(builder_.CreateLoad(ptr_ty, bp.ptr, "field.arc.ctrl"));
                            ArcCtrlLayout layout = lower_arc_ctrl_type(*bp.pointee_type.elem);
                            if (layout.ctrl_ty == nullptr) {
                                return {};
                            }
                            bp.ptr = tag(builder_.CreateStructGEP(
                                layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "field.arc.payload"));
                        } else if (bp.pointee_type.kind != TypeKind::Own) {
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
                    if (!allow_move && unwrap_own(f_type).kind == TypeKind::StackBuf) {
                        TypedValue tv;
                        tv.val = fptr;
                        tv.type = std::move(f_type);
                        tv.owner_alloca = bp.rooted_in_borrow ? nullptr : bp.owner_alloca;
                        tv.owner_live_flag = bp.rooted_in_borrow ? nullptr : bp.owner_live_flag;
                        tv.owner_type =
                            bp.rooted_in_borrow ? TelosType{} : std::move(bp.owner_type);
                        tv.place_ptr = fptr;
                        tv.is_projected = true;
                        tv.rooted_in_borrow = bp.rooted_in_borrow;
                        return tv;
                    }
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
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                if (!node.slice || !node.offset) {
                    set_error("Null operand in SliceLoadLe");
                    return {};
                }
                TypedValue sv =
                    lower_expr(*node.slice, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (sv.val == nullptr) {
                    return {};
                }
                TypedValue ov =
                    lower_expr(*node.offset, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (ov.val == nullptr) {
                    return {};
                }
                const TelosType* elem_ty = nullptr;
                llvm::Value* sb_val = load_slice_or_buf_value(sv, elem_ty, "SliceLoadLe");
                if (sb_val == nullptr || elem_ty == nullptr) {
                    return {};
                }
                if (elem_ty->kind != TypeKind::U8) {
                    set_error("SliceLoadLe requires u8 element type during LLVM lowering");
                    return {};
                }
                llvm::Type* int_ty = (node.target_type.kind == TypeKind::U64)
                                         ? llvm::Type::getInt64Ty(ctx_)
                                         : llvm::Type::getInt32Ty(ctx_);
                llvm::Value* data_ptr =
                    tag(builder_.CreateExtractValue(sb_val, {0}, "slice_le.data"));
                llvm::Value* ofs64 = ov.val;
                if (unwrap_own(ov.type).kind == TypeKind::I32) {
                    ofs64 = tag(builder_.CreateSExt(
                        ov.val, llvm::Type::getInt64Ty(ctx_), "ofs.sext"));
                }
                // Z3 proved 0 <= ofs64 <= len - width -> zero runtime bounds check!
                llvm::Value* byte_ptr = tag(builder_.CreateInBoundsGEP(
                    llvm::Type::getInt8Ty(ctx_), data_ptr, ofs64, "slice_le.ptr"));
                llvm::Value* val = tag(builder_.CreateAlignedLoad(
                    int_ty, byte_ptr, llvm::Align(1), "slice_le.val"));
                if (llvm_mod_->getDataLayout().isBigEndian()) {
                    llvm::Function* bswap = llvm::Intrinsic::getDeclaration(
                        llvm_mod_.get(), llvm::Intrinsic::bswap, {int_ty});
                    val = tag(builder_.CreateCall(bswap, {val}, "slice_le.bswap"));
                }
                TypedValue tv;
                tv.val = val;
                tv.type = node.target_type;
                return tv;
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (!node.slice || !node.start || !node.len) {
                    set_error("Null operand in SubSlice");
                    return {};
                }
                TypedValue sv =
                    lower_expr(*node.slice, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (sv.val == nullptr) {
                    return {};
                }
                TypedValue startv =
                    lower_expr(*node.start, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (startv.val == nullptr) {
                    return {};
                }
                TypedValue lenv =
                    lower_expr(*node.len, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (lenv.val == nullptr) {
                    return {};
                }
                const TelosType* elem_ty = nullptr;
                llvm::Value* sb_val = load_slice_or_buf_value(sv, elem_ty, "SubSlice");
                if (sb_val == nullptr || elem_ty == nullptr) {
                    return {};
                }
                if (elem_ty->kind != TypeKind::U8) {
                    set_error("SubSlice requires u8 element type during LLVM lowering");
                    return {};
                }
                llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Value* base_ptr =
                    tag(builder_.CreateExtractValue(sb_val, {0}, "subslice.base"));
                llvm::Value* null_ptr = llvm::ConstantPointerNull::get(ptr_ty);
                llvm::Value* is_null =
                    tag(builder_.CreateICmpEQ(base_ptr, null_ptr, "subslice.is_null"));
                llvm::Value* shifted_ptr =
                    tag(builder_.CreateInBoundsGEP(i8_ty, base_ptr, startv.val, "subslice.gep"));
                llvm::Value* new_ptr =
                    tag(builder_.CreateSelect(is_null, null_ptr, shifted_ptr, "subslice.ptr"));
                llvm::Value* res = llvm::PoisonValue::get(sb_val->getType());
                res = tag(builder_.CreateInsertValue(res, new_ptr, {0}, "subslice.set_ptr"));
                res = tag(builder_.CreateInsertValue(res, lenv.val, {1}, "subslice.set_len"));
                TypedValue tv;
                tv.val = res;
                tv.type = unwrap_own(sv.type);
                tv.rooted_in_borrow = true;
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
                if ((cur->kind != TypeKind::Buf && cur->kind != TypeKind::StackBuf) ||
                    !cur->elem) {
                    set_error("BufAsSlice/BufAsMutSlice on non-buf variable: " + node.var_name);
                    return {};
                }
                llvm::Value* data_ptr = nullptr;
                llvm::Value* len_val = nullptr;
                if (cur->kind == TypeKind::StackBuf) {
                    if (is_ref) {
                        data_ptr = tag(builder_.CreateLoad(
                            llvm::PointerType::getUnqual(ctx_),
                            slot->alloca,
                            node.var_name + ".ptr"));
                    } else {
                        data_ptr = slot->alloca;
                    }
                    len_val =
                        llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), cur->array_len);
                } else {
                    llvm::StructType* bty = lower_buf_type(*cur->elem);
                    llvm::Value* buf_val = nullptr;
                    if (is_ref) {
                        llvm::Value* buf_ptr = tag(builder_.CreateLoad(
                            llvm::PointerType::getUnqual(ctx_),
                            slot->alloca,
                            node.var_name + ".ptr"));
                        buf_val = tag(builder_.CreateLoad(bty, buf_ptr, node.var_name + ".buf"));
                    } else {
                        buf_val =
                            tag(builder_.CreateLoad(bty, slot->alloca, node.var_name + ".buf"));
                    }
                    data_ptr = tag(builder_.CreateExtractValue(buf_val, {0}, "buf.data"));
                    len_val = tag(builder_.CreateExtractValue(buf_val, {1}, "buf.len"));
                }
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
                const uint64_t box_eff_align = effective_type_align(node.elem_type);
                llvm::Value* raw_ptr = nullptr;
                llvm::Value* alloc_failed = nullptr;
                if (box_eff_align > 16) {
                    llvm::AllocaInst* out_slot =
                        create_entry_alloca(cur_fn, ptr_ty, "box.aligned_out");
                    tag(builder_.CreateStore(llvm::ConstantPointerNull::get(ptr_ty), out_slot));
                    llvm::Value* rc = tag(builder_.CreateCall(
                        get_or_declare_posix_memalign(),
                        {out_slot,
                         llvm::ConstantInt::get(i64_ty, box_eff_align),
                         llvm::ConstantInt::get(i64_ty, alloc_bytes)},
                        "box.memalign"));
                    raw_ptr = tag(builder_.CreateLoad(ptr_ty, out_slot, "box.raw"));
                    llvm::Value* bad_rc = tag(builder_.CreateICmpNE(
                        rc, llvm::ConstantInt::getSigned(i32_ty, 0), "box.rc.err"));
                    llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                        raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "box.isnull"));
                    alloc_failed = tag(builder_.CreateOr(bad_rc, is_null, "box.fail"));
                } else {
                    raw_ptr = tag(builder_.CreateCall(
                        get_or_declare_malloc(),
                        {llvm::ConstantInt::get(i64_ty, alloc_bytes)},
                        "box.raw"));
                    alloc_failed = tag(builder_.CreateICmpEQ(
                        raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "box.isnull"));
                }

                llvm::AllocaInst* res_alloca =
                    create_entry_alloca(cur_fn, rty, "box_new.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "box.ok", cur_fn);
                llvm::BasicBlock* err_bb = llvm::BasicBlock::Create(ctx_, "box.err", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "box.done", cur_fn);
                tag(builder_.CreateCondBr(alloc_failed, err_bb, ok_bb));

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
                const uint64_t req_align = std::max<uint64_t>(
                    static_cast<uint64_t>(node.align_bytes),
                    effective_type_align(node.elem_type));
                llvm::Value* raw_ptr = nullptr;
                llvm::Value* alloc_failed = nullptr;
                if (req_align > 16) {
                    llvm::AllocaInst* out_slot =
                        create_entry_alloca(cur_fn, ptr_ty, "buf.aligned_out");
                    tag(builder_.CreateStore(llvm::ConstantPointerNull::get(ptr_ty), out_slot));
                    llvm::Value* rc = tag(builder_.CreateCall(
                        get_or_declare_posix_memalign(),
                        {out_slot, llvm::ConstantInt::get(i64_ty, req_align), req_bytes},
                        "buf.memalign"));
                    raw_ptr = tag(builder_.CreateLoad(ptr_ty, out_slot, "buf.raw"));
                    llvm::Value* bad_rc = tag(builder_.CreateICmpNE(
                        rc, llvm::ConstantInt::getSigned(i32_ty, 0), "buf.rc.err"));
                    llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                        raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "buf.isnull"));
                    alloc_failed = tag(builder_.CreateOr(bad_rc, is_null, "buf.fail"));
                } else {
                    raw_ptr = tag(builder_.CreateCall(
                        get_or_declare_malloc(), {req_bytes}, "buf.raw"));
                    alloc_failed = tag(builder_.CreateICmpEQ(
                        raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "buf.isnull"));
                }
                tag(builder_.CreateCondBr(alloc_failed, err_bb, ok_bb));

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
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                const TelosType sb_ty = TelosType::make_stack_buf(node.elem_type, node.len);
                llvm::Type* arr_ty = lower_mem_type(sb_ty);
                if (arr_ty == nullptr) {
                    return {};
                }
                return TypedValue{llvm::ConstantAggregateZero::get(arr_ty), sb_ty};
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                if (!node.cap) {
                    set_error("Null cap in ArenaCreate during LLVM lowering");
                    return {};
                }
                TypedValue cv =
                    lower_expr(*node.cap, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (cv.val == nullptr) {
                    return {};
                }
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Value* cap64 = cv.val;
                if (unwrap_own(cv.type).kind == TypeKind::I32) {
                    cap64 = tag(builder_.CreateSExt(cv.val, i64_ty, "arena.cap.sext"));
                }
                const TelosType arena_ty{TypeKind::Arena};
                const TelosType err_ty{TypeKind::I32};
                llvm::StructType* aty = lower_arena_type();
                llvm::StructType* rty = lower_result_type(arena_ty, err_ty);
                if (aty == nullptr || rty == nullptr) {
                    return {};
                }
                llvm::Value* is_neg = tag(builder_.CreateICmpSLT(
                    cap64, llvm::ConstantInt::getSigned(i64_ty, 0), "arena.neg"));
                llvm::AllocaInst* res_alloca =
                    create_entry_alloca(cur_fn, rty, "arena_create.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                llvm::BasicBlock* alloc_bb =
                    llvm::BasicBlock::Create(ctx_, "arena.alloc", cur_fn);
                llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "arena.ok", cur_fn);
                llvm::BasicBlock* err_bb = llvm::BasicBlock::Create(ctx_, "arena.err", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "arena.done", cur_fn);
                tag(builder_.CreateCondBr(is_neg, err_bb, alloc_bb));

                builder_.SetInsertPoint(alloc_bb);
                llvm::Value* is_zero = tag(builder_.CreateICmpEQ(
                    cap64, llvm::ConstantInt::get(i64_ty, 0), "arena.zero"));
                llvm::Value* req_bytes = tag(builder_.CreateSelect(
                    is_zero, llvm::ConstantInt::get(i64_ty, 1), cap64, "arena.req"));
                const uint64_t req_align =
                    std::max<uint64_t>(static_cast<uint64_t>(node.align_bytes), 16u);
                llvm::Value* raw_ptr = nullptr;
                llvm::Value* alloc_failed = nullptr;
                if (req_align > 16) {
                    llvm::AllocaInst* out_slot =
                        create_entry_alloca(cur_fn, ptr_ty, "arena.aligned_out");
                    tag(builder_.CreateStore(llvm::ConstantPointerNull::get(ptr_ty), out_slot));
                    llvm::Value* rc = tag(builder_.CreateCall(
                        get_or_declare_posix_memalign(),
                        {out_slot, llvm::ConstantInt::get(i64_ty, req_align), req_bytes},
                        "arena.memalign"));
                    raw_ptr = tag(builder_.CreateLoad(ptr_ty, out_slot, "arena.raw"));
                    llvm::Value* bad_rc = tag(builder_.CreateICmpNE(
                        rc, llvm::ConstantInt::getSigned(i32_ty, 0), "arena.rc.err"));
                    llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                        raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "arena.isnull"));
                    alloc_failed = tag(builder_.CreateOr(bad_rc, is_null, "arena.fail"));
                } else {
                    raw_ptr = tag(builder_.CreateCall(
                        get_or_declare_malloc(), {req_bytes}, "arena.raw"));
                    alloc_failed = tag(builder_.CreateICmpEQ(
                        raw_ptr, llvm::ConstantPointerNull::get(ptr_ty), "arena.isnull"));
                }
                tag(builder_.CreateCondBr(alloc_failed, err_bb, ok_bb));

                builder_.SetInsertPoint(ok_bb);
                llvm::Value* arena_val = llvm::PoisonValue::get(aty);
                arena_val = tag(builder_.CreateInsertValue(arena_val, raw_ptr, {0}, "arena.base"));
                arena_val = tag(builder_.CreateInsertValue(arena_val, cap64, {1}, "arena.cap"));
                arena_val = tag(builder_.CreateInsertValue(
                    arena_val, llvm::ConstantInt::get(i64_ty, 0), {2}, "arena.off"));
                llvm::Value* ok_tag_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 0, "arena.ok.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag_ptr));
                llvm::Value* ok_pay_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 1, "arena.ok.payload"));
                tag(builder_.CreateStore(arena_val, ok_pay_ptr));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(err_bb);
                llvm::Value* err_tag_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 0, "arena.err.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag_ptr));
                llvm::Value* err_pay_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 1, "arena.err.payload"));
                tag(builder_.CreateStore(
                    llvm::ConstantInt::getSigned(i32_ty, -1), err_pay_ptr));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return finalize_rvalue(
                    tag(builder_.CreateLoad(rty, res_alloca, "arena_create")),
                    TelosType::make_result(arena_ty, err_ty),
                    cur_fn,
                    allow_move,
                    "arena_create",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                if (!node.len) {
                    set_error("Null len in ArenaAlloc during LLVM lowering");
                    return {};
                }
                const VarSlot* slot = lookup_var(scopes, node.var_name);
                if (slot == nullptr) {
                    set_error("ArenaAlloc on undeclared variable: " + node.var_name);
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
                const TelosType ms_ty = TelosType::make_mut_slice(node.elem_type);
                const TelosType err_ty{TypeKind::I32};
                llvm::StructType* aty = lower_arena_type();
                llvm::StructType* msty = lower_mut_slice_type(node.elem_type);
                llvm::StructType* rty = lower_result_type(ms_ty, err_ty);
                if (aty == nullptr || msty == nullptr || rty == nullptr) {
                    return {};
                }

                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);

                const TelosType* cur = &slot->telos_type;
                bool is_mut_ref = false;
                while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::MutRef) && cur->elem) {
                    if (cur->kind == TypeKind::MutRef) is_mut_ref = true;
                    cur = cur->elem.get();
                }
                llvm::Value* arena_ptr =
                    is_mut_ref
                        ? tag(builder_.CreateLoad(ptr_ty, slot->alloca, node.var_name + ".ptr"))
                        : static_cast<llvm::Value*>(slot->alloca);

                llvm::Value* base_ptr = tag(builder_.CreateLoad(
                    ptr_ty,
                    tag(builder_.CreateStructGEP(aty, arena_ptr, 0, "arena.base.ptr")),
                    "arena.base"));
                llvm::Value* cap_val = tag(builder_.CreateLoad(
                    i64_ty,
                    tag(builder_.CreateStructGEP(aty, arena_ptr, 1, "arena.cap.ptr")),
                    "arena.cap"));
                llvm::Value* off_ptr =
                    tag(builder_.CreateStructGEP(aty, arena_ptr, 2, "arena.off.ptr"));
                llvm::Value* cur_off = tag(builder_.CreateLoad(i64_ty, off_ptr, "arena.off"));

                llvm::Value* len64 = lv.val;
                if (unwrap_own(lv.type).kind == TypeKind::I32) {
                    len64 = tag(builder_.CreateSExt(lv.val, i64_ty, "arena.len.sext"));
                }
                const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
                const uint64_t elem_size = std::max<uint64_t>(1, dl.getTypeAllocSize(elem_mem_ty));
                const uint64_t req_align = std::max<uint64_t>(
                    1u, std::max<uint64_t>(static_cast<uint64_t>(node.align_bytes),
                                           effective_type_align(node.elem_type)));
                const uint64_t align_mask = req_align - 1u;

                llvm::Function* sadd_ov = llvm::Intrinsic::getDeclaration(
                    llvm_mod_.get(), llvm::Intrinsic::sadd_with_overflow, {i64_ty});
                llvm::Function* smul_ov = llvm::Intrinsic::getDeclaration(
                    llvm_mod_.get(), llvm::Intrinsic::smul_with_overflow, {i64_ty});

                llvm::Value* align_pair = tag(builder_.CreateCall(
                    sadd_ov, {cur_off, llvm::ConstantInt::get(i64_ty, align_mask)}, "arena.al"));
                llvm::Value* off_plus_mask =
                    tag(builder_.CreateExtractValue(align_pair, {0}, "arena.al.sum"));
                llvm::Value* align_ov =
                    tag(builder_.CreateExtractValue(align_pair, {1}, "arena.al.ov"));
                llvm::Value* aligned_off = tag(builder_.CreateAnd(
                    off_plus_mask,
                    llvm::ConstantInt::get(i64_ty, ~align_mask),
                    "arena.aligned_off"));

                llvm::Value* is_neg = tag(builder_.CreateICmpSLT(
                    len64, llvm::ConstantInt::getSigned(i64_ty, 0), "arena.len.neg"));
                llvm::Value* mul_pair = tag(builder_.CreateCall(
                    smul_ov, {len64, llvm::ConstantInt::get(i64_ty, elem_size)}, "arena.mul"));
                llvm::Value* total_bytes =
                    tag(builder_.CreateExtractValue(mul_pair, {0}, "arena.bytes"));
                llvm::Value* mul_ov =
                    tag(builder_.CreateExtractValue(mul_pair, {1}, "arena.mul.ov"));

                llvm::Value* end_pair = tag(builder_.CreateCall(
                    sadd_ov, {aligned_off, total_bytes}, "arena.end"));
                llvm::Value* new_off =
                    tag(builder_.CreateExtractValue(end_pair, {0}, "arena.new_off"));
                llvm::Value* end_ov =
                    tag(builder_.CreateExtractValue(end_pair, {1}, "arena.end.ov"));
                llvm::Value* oom = tag(builder_.CreateICmpSGT(new_off, cap_val, "arena.oom"));

                llvm::Value* bad = tag(builder_.CreateOr(is_neg, align_ov, "arena.bad0"));
                bad = tag(builder_.CreateOr(bad, mul_ov, "arena.bad1"));
                bad = tag(builder_.CreateOr(bad, end_ov, "arena.bad2"));
                bad = tag(builder_.CreateOr(bad, oom, "arena.bad3"));

                llvm::AllocaInst* res_alloca =
                    create_entry_alloca(cur_fn, rty, "arena_alloc.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                llvm::BasicBlock* ok_bb =
                    llvm::BasicBlock::Create(ctx_, "arena_alloc.ok", cur_fn);
                llvm::BasicBlock* err_bb =
                    llvm::BasicBlock::Create(ctx_, "arena_alloc.err", cur_fn);
                llvm::BasicBlock* done_bb =
                    llvm::BasicBlock::Create(ctx_, "arena_alloc.done", cur_fn);
                tag(builder_.CreateCondBr(bad, err_bb, ok_bb));

                builder_.SetInsertPoint(ok_bb);
                tag(builder_.CreateStore(new_off, off_ptr));
                llvm::Value* data_ptr =
                    tag(builder_.CreateInBoundsGEP(i8_ty, base_ptr, aligned_off, "arena.slice.ptr"));
                llvm::Value* ms_val = llvm::PoisonValue::get(msty);
                ms_val = tag(builder_.CreateInsertValue(ms_val, data_ptr, {0}, "arena.ms.p0"));
                ms_val = tag(builder_.CreateInsertValue(ms_val, len64, {1}, "arena.ms.p1"));
                llvm::Value* ok_tag_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 0, "arena_alloc.ok.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag_ptr));
                llvm::Value* ok_pay_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 1, "arena_alloc.ok.payload"));
                tag(builder_.CreateStore(ms_val, ok_pay_ptr));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(err_bb);
                llvm::Value* err_tag_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 0, "arena_alloc.err.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag_ptr));
                llvm::Value* err_pay_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 1, "arena_alloc.err.payload"));
                tag(builder_.CreateStore(
                    llvm::ConstantInt::getSigned(i32_ty, -1), err_pay_ptr));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return TypedValue{
                    tag(builder_.CreateLoad(rty, res_alloca, "arena_alloc")),
                    TelosType::make_result(ms_ty, err_ty)};
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                constexpr bool is_used = std::is_same_v<T, Expr::ArenaUsed>;
                if (!node.arena) {
                    set_error("Null arena in ArenaUsed/ArenaCap");
                    return {};
                }
                TypedValue av =
                    lower_expr(*node.arena, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (av.val == nullptr) {
                    return {};
                }
                const TelosType* cur = &av.type;
                bool is_ref = false;
                while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::Ref ||
                        cur->kind == TypeKind::MutRef) && cur->elem) {
                    if (cur->kind == TypeKind::Ref || cur->kind == TypeKind::MutRef) is_ref = true;
                    cur = cur->elem.get();
                }
                llvm::StructType* aty = lower_arena_type();
                llvm::Value* a_val = is_ref
                                         ? tag(builder_.CreateLoad(aty, av.val, "arena.ref.load"))
                                         : av.val;
                llvm::Value* field_val = tag(builder_.CreateExtractValue(
                    a_val, {is_used ? 2u : 1u}, is_used ? "arena.used" : "arena.cap"));
                return {field_val, TelosType{TypeKind::I64}};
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
                        sret_alloca->setAlignment(abi.ret.align);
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
            } else if constexpr (std::is_same_v<T, Expr::FnAddr>) {
                auto it = callee_map_.find(node.callee_id);
                auto abi_it = callee_abi_.find(node.callee_id);
                if (it == callee_map_.end() || abi_it == callee_abi_.end()) {
                    set_error("Unknown callee_id in FnAddr during LLVM lowering: " +
                              node.callee_id);
                    return {};
                }
                std::vector<TelosType> ptys;
                ptys.reserve(abi_it->second.params.size());
                for (const auto& p : abi_it->second.params) {
                    ptys.push_back(p.telos_type);
                }
                return TypedValue{
                    it->second,
                    TelosType::make_fn_ptr(std::move(ptys), abi_it->second.ret.telos_type)};
            } else if constexpr (std::is_same_v<T, Expr::FnPtrNull>) {
                return TypedValue{
                    llvm::ConstantPointerNull::get(llvm::PointerType::getUnqual(ctx_)),
                    node.fn_ptr_type};
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                if (!node.operand) {
                    set_error("Null operand in FnPtrIsNull during LLVM lowering");
                    return {};
                }
                TypedValue ov =
                    lower_expr(*node.operand, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (ov.val == nullptr) {
                    return {};
                }
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                    ov.val, llvm::ConstantPointerNull::get(ptr_ty), "fn_ptr.is_null"));
                return TypedValue{is_null, TelosType{TypeKind::Bool}};
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (!node.callee) {
                    set_error("Null callee in CallIndirect during LLVM lowering");
                    return {};
                }
                TypedValue fv =
                    lower_expr(*node.callee, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (fv.val == nullptr) {
                    return {};
                }
                const TelosType& fn_ty = unwrap_own(fv.type);
                if (fn_ty.kind != TypeKind::FnPtr || !fn_ty.elem) {
                    set_error("CallIndirect callee is not FnPtr during LLVM lowering: " +
                              type_to_string(fv.type));
                    return {};
                }
                if (node.args.size() != fn_ty.fn_params.size()) {
                    set_error("Argument count mismatch in CallIndirect");
                    return {};
                }
                std::vector<ParamDecl> synth_params;
                synth_params.reserve(fn_ty.fn_params.size());
                for (size_t k = 0; k < fn_ty.fn_params.size(); ++k) {
                    synth_params.push_back(ParamDecl{"p" + std::to_string(k), fn_ty.fn_params[k]});
                }
                auto abi_opt = compute_fn_abi(
                    synth_params, *fn_ty.elem, /*is_c_abi_boundary=*/true, "call_indirect");
                if (!abi_opt.has_value()) {
                    return {};
                }
                const FnAbi& abi = *abi_opt;
                llvm::FunctionType* llvm_fty = make_llvm_fn_type(abi);

                std::vector<llvm::Value*> call_args;
                call_args.reserve(node.args.size() + (abi.ret.kind == AbiKind::SRet ? 1 : 0));
                llvm::AllocaInst* sret_alloca = nullptr;
                if (abi.ret.kind == AbiKind::SRet) {
                    sret_alloca = create_entry_alloca(cur_fn, abi.ret.mem_ty, "icall.sret");
                    sret_alloca->setAlignment(abi.ret.align);
                    call_args.push_back(sret_alloca);
                }
                for (size_t k = 0; k < node.args.size(); ++k) {
                    TypedValue av =
                        lower_expr(node.args[k], cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (av.val == nullptr) {
                        return {};
                    }
                    llvm::Value* packed = pack_value_for_abi(
                        av.val, abi.params[k], cur_fn, "iarg" + std::to_string(k));
                    call_args.push_back(packed);
                }
                llvm::CallInst* ci = llvm_fty->getReturnType()->isVoidTy()
                                         ? tag(builder_.CreateCall(llvm_fty, fv.val, call_args))
                                         : tag(builder_.CreateCall(llvm_fty, fv.val, call_args, "icall"));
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
                        abi.ret.mem_ty, sret_alloca, abi.ret.align, "icall.sret.val"));
                    return finalize_rvalue(
                        loaded, abi.ret.telos_type, cur_fn, allow_move, "icall.sret",
                        scopes.size() - 1);
                }
                if (abi.ret.telos_type.kind == TypeKind::Void) {
                    return {ci, TelosType{TypeKind::Void}};
                }
                llvm::Value* unpacked =
                    unpack_value_from_abi(ci, abi.ret, cur_fn, "icall.ret");
                return finalize_rvalue(
                    unpacked, abi.ret.telos_type, cur_fn, allow_move, "icall.ret",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::CondVarNew>) {
                llvm::ArrayType* cv_ty = lower_condvar_type();
                if (cv_ty == nullptr) {
                    return {};
                }
                return TypedValue{llvm::ConstantAggregateZero::get(cv_ty),
                                  TelosType::make_condvar()};
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                if (!require_x86_64_linux("CondVarWaitTimeout")) {
                    return {};
                }
                if (!node.condvar || !node.mutex || !node.timeout_ns) {
                    set_error("Null operand in CondVarWaitTimeout during LLVM lowering");
                    return {};
                }
                llvm::Value* cv_ptr =
                    lower_condvar_ptr(*node.condvar, cur_fn, scopes, depth + 1);
                if (cv_ptr == nullptr) {
                    return {};
                }
                SyncTarget mtx = lower_mutex_ptr(*node.mutex, cur_fn, scopes, depth + 1);
                if (mtx.ptr == nullptr) {
                    return {};
                }
                TypedValue tv =
                    lower_expr(*node.timeout_ns, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (tv.val == nullptr) {
                    return {};
                }
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::StructType* ts_ty = llvm::StructType::get(ctx_, {i64_ty, i64_ty});
                llvm::AllocaInst* ts_alloca =
                    create_entry_alloca(cur_fn, ts_ty, "cv.timedwait.ts");
                ts_alloca->setAlignment(llvm::Align(8));
                // PTHREAD_COND_INITIALIZER uses CLOCK_REALTIME (0) on Linux glibc.
                tag(builder_.CreateCall(
                    get_or_declare_clock_gettime(),
                    {llvm::ConstantInt::getSigned(i32_ty, 0), ts_alloca}));
                llvm::Value* sec_ptr =
                    tag(builder_.CreateStructGEP(ts_ty, ts_alloca, 0, "ts.sec.ptr"));
                llvm::Value* nsec_ptr =
                    tag(builder_.CreateStructGEP(ts_ty, ts_alloca, 1, "ts.nsec.ptr"));
                llvm::Value* cur_sec = tag(builder_.CreateLoad(i64_ty, sec_ptr, "ts.sec"));
                llvm::Value* cur_nsec = tag(builder_.CreateLoad(i64_ty, nsec_ptr, "ts.nsec"));
                llvm::Constant* billion = llvm::ConstantInt::getSigned(i64_ty, 1000000000LL);
                llvm::Value* add_sec =
                    tag(builder_.CreateSDiv(tv.val, billion, "cv.add_sec"));
                llvm::Value* add_nsec =
                    tag(builder_.CreateSRem(tv.val, billion, "cv.add_nsec"));
                llvm::Value* sum_nsec =
                    tag(builder_.CreateAdd(cur_nsec, add_nsec, "cv.sum_nsec"));
                llvm::Value* overflow =
                    tag(builder_.CreateICmpSGE(sum_nsec, billion, "cv.nsec_ov"));
                llvm::Value* carry = tag(builder_.CreateSelect(
                    overflow,
                    llvm::ConstantInt::getSigned(i64_ty, 1),
                    llvm::ConstantInt::getSigned(i64_ty, 0),
                    "cv.carry"));
                llvm::Value* final_nsec = tag(builder_.CreateSelect(
                    overflow,
                    tag(builder_.CreateSub(sum_nsec, billion, "cv.wrap_nsec")),
                    sum_nsec,
                    "cv.final_nsec"));
                llvm::Value* final_sec = tag(builder_.CreateAdd(
                    tag(builder_.CreateAdd(cur_sec, add_sec, "cv.sec_tmp")),
                    carry,
                    "cv.final_sec"));
                tag(builder_.CreateStore(final_sec, sec_ptr));
                tag(builder_.CreateStore(final_nsec, nsec_ptr));
                llvm::Value* rc = tag(builder_.CreateCall(
                    get_or_declare_pthread_cond_timedwait(),
                    {cv_ptr, mtx.ptr, ts_alloca},
                    "cv.timedwait.rc"));
                // ETIMEDOUT == 110 on Linux x86-64 -> returns true iff woken before timeout.
                llvm::Value* woke = tag(builder_.CreateICmpNE(
                    rc, llvm::ConstantInt::getSigned(i32_ty, 110), "cv.woke"));
                return TypedValue{woke, TelosType{TypeKind::Bool}};
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                if (!require_x86_64_linux("RwLockNew")) {
                    return {};
                }
                if (!node.init) {
                    set_error("Null init in RwLockNew during LLVM lowering");
                    return {};
                }
                TypedValue iv =
                    lower_expr(*node.init, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (iv.val == nullptr) {
                    return {};
                }
                llvm::StructType* rty = lower_rwlock_type(node.elem_type);
                if (rty == nullptr) {
                    return {};
                }
                llvm::AllocaInst* tmp = create_entry_alloca(cur_fn, rty, "rwlock_new");
                const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
                tmp->setAlignment(llvm::Align(std::max<uint64_t>(
                    {8u, dl.getABITypeAlign(rty).value(), effective_type_align(node.elem_type)})));
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), tmp));
                llvm::Value* data_ptr =
                    tag(builder_.CreateStructGEP(rty, tmp, 1, "rwlock_new.data"));
                tag(builder_.CreateStore(to_mem_value(iv.val, node.elem_type), data_ptr));
                return finalize_rvalue(
                    tag(builder_.CreateLoad(rty, tmp, "rwlock_new.val")),
                    TelosType::make_rwlock(node.elem_type),
                    cur_fn,
                    allow_move,
                    "rwlock_new",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                if (!node.value) {
                    set_error("Null value in ArcNew during LLVM lowering");
                    return {};
                }
                TypedValue vv =
                    lower_expr(*node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (vv.val == nullptr) {
                    return {};
                }
                ArcCtrlLayout layout = lower_arc_ctrl_type(node.elem_type);
                if (layout.ctrl_ty == nullptr) {
                    return {};
                }
                const TelosType arc_ty = TelosType::make_arc(node.elem_type);
                const TelosType err_ty{TypeKind::I32};
                llvm::StructType* rty = lower_result_type(arc_ty, err_ty);
                if (rty == nullptr) {
                    return {};
                }
                const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
                const uint64_t alloc_bytes =
                    std::max<uint64_t>(16u, dl.getTypeAllocSize(layout.ctrl_ty));
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Value* mem_val = to_mem_value(vv.val, node.elem_type);

                llvm::Value* ctrl_ptr = nullptr;
                llvm::Value* alloc_failed = nullptr;
                if (layout.align > 16u) {
                    llvm::AllocaInst* out_slot =
                        create_entry_alloca(cur_fn, ptr_ty, "arc.aligned_out");
                    tag(builder_.CreateStore(llvm::ConstantPointerNull::get(ptr_ty), out_slot));
                    llvm::Value* rc = tag(builder_.CreateCall(
                        get_or_declare_posix_memalign(),
                        {out_slot,
                         llvm::ConstantInt::get(i64_ty, layout.align),
                         llvm::ConstantInt::get(i64_ty, alloc_bytes)},
                        "arc.memalign"));
                    ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, out_slot, "arc.ctrl"));
                    llvm::Value* bad_rc = tag(builder_.CreateICmpNE(
                        rc, llvm::ConstantInt::getSigned(i32_ty, 0), "arc.rc.err"));
                    llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                        ctrl_ptr, llvm::ConstantPointerNull::get(ptr_ty), "arc.isnull"));
                    alloc_failed = tag(builder_.CreateOr(bad_rc, is_null, "arc.fail"));
                } else {
                    ctrl_ptr = tag(builder_.CreateCall(
                        get_or_declare_malloc(),
                        {llvm::ConstantInt::get(i64_ty, alloc_bytes)},
                        "arc.ctrl"));
                    alloc_failed = tag(builder_.CreateICmpEQ(
                        ctrl_ptr, llvm::ConstantPointerNull::get(ptr_ty), "arc.isnull"));
                }

                llvm::AllocaInst* res_alloca =
                    create_entry_alloca(cur_fn, rty, "arc_new.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "arc.ok", cur_fn);
                llvm::BasicBlock* err_bb = llvm::BasicBlock::Create(ctx_, "arc.err", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "arc.done", cur_fn);
                tag(builder_.CreateCondBr(alloc_failed, err_bb, ok_bb));

                builder_.SetInsertPoint(ok_bb);
                llvm::Value* cnt_ptr =
                    tag(builder_.CreateStructGEP(layout.ctrl_ty, ctrl_ptr, 0, "arc.cnt.ptr"));
                tag(builder_.CreateStore(llvm::ConstantInt::get(i64_ty, 1), cnt_ptr));
                llvm::Value* hook_ptr =
                    tag(builder_.CreateStructGEP(layout.ctrl_ty, ctrl_ptr, 1, "arc.hook.ptr"));
                tag(builder_.CreateStore(llvm::ConstantPointerNull::get(ptr_ty), hook_ptr));
                llvm::Value* pay_ptr = tag(builder_.CreateStructGEP(
                    layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "arc.payload.ptr"));
                tag(builder_.CreateStore(mem_val, pay_ptr));
                llvm::Value* ok_tag_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 0, "arc.ok.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag_ptr));
                llvm::Value* ok_pay_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 1, "arc.ok.payload"));
                tag(builder_.CreateStore(ctrl_ptr, ok_pay_ptr));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(err_bb);
                if (type_needs_drop(node.elem_type)) {
                    llvm::AllocaInst* drop_tmp = create_entry_alloca(
                        cur_fn, lower_mem_type(node.elem_type), "arc.oom.drop");
                    tag(builder_.CreateStore(mem_val, drop_tmp));
                    emit_drop_value(drop_tmp, node.elem_type, cur_fn, 0);
                }
                llvm::Value* err_tag_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 0, "arc.err.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag_ptr));
                llvm::Value* err_pay_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 1, "arc.err.payload"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, -12), err_pay_ptr));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return finalize_rvalue(
                    tag(builder_.CreateLoad(rty, res_alloca, "arc_new")),
                    TelosType::make_result(arc_ty, err_ty),
                    cur_fn,
                    allow_move,
                    "arc_new",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> ||
                                 std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount>) {
                if (!node.arc) {
                    set_error("Null arc operand during LLVM lowering");
                    return {};
                }
                TypedValue av =
                    lower_expr(*node.arc, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (av.val == nullptr) {
                    return {};
                }
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Value* ctrl_ptr = av.val;
                const TelosType* cur_ty = &av.type;
                while ((cur_ty->kind == TypeKind::Own || cur_ty->kind == TypeKind::Ref ||
                        cur_ty->kind == TypeKind::MutRef) && cur_ty->elem) {
                    if (cur_ty->kind == TypeKind::Ref || cur_ty->kind == TypeKind::MutRef) {
                        ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, ctrl_ptr, "arc.ref.ctrl"));
                    }
                    cur_ty = cur_ty->elem.get();
                }
                if (cur_ty->kind != TypeKind::Arc || !cur_ty->elem) {
                    set_error("Arc operation on non-Arc type during LLVM lowering: " +
                              type_to_string(av.type));
                    return {};
                }
                const TelosType elem_ty = *cur_ty->elem;
                if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                    llvm::AtomicRMWInst* rmw = builder_.CreateAtomicRMW(
                        llvm::AtomicRMWInst::Add,
                        ctrl_ptr,
                        llvm::ConstantInt::get(i64_ty, 1),
                        llvm::Align(8),
                        llvm::AtomicOrdering::Monotonic);
                    rmw->setName("arc.clone.prev");
                    tag(rmw);
                    return finalize_rvalue(
                        ctrl_ptr,
                        TelosType::make_arc(elem_ty),
                        cur_fn,
                        allow_move,
                        "arc_clone",
                        scopes.size() - 1);
                } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                    ArcCtrlLayout layout = lower_arc_ctrl_type(elem_ty);
                    if (layout.ctrl_ty == nullptr) {
                        return {};
                    }
                    llvm::Value* pay_ptr = tag(builder_.CreateStructGEP(
                        layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "arc.deref.ptr"));
                    TypedValue tv;
                    tv.val = pay_ptr;
                    tv.type = TelosType::make_ref(elem_ty);
                    tv.place_ptr = pay_ptr;
                    tv.rooted_in_borrow = true;
                    return tv;
                } else {
                    llvm::LoadInst* ld = builder_.CreateLoad(i64_ty, ctrl_ptr, "arc.strong_count");
                    ld->setAtomic(llvm::AtomicOrdering::Acquire);
                    ld->setAlignment(llvm::Align(8));
                    tag(ld);
                    return TypedValue{ld, TelosType{TypeKind::I64}};
                }
            } else if constexpr (std::is_same_v<T, Expr::ClockMonotonicNs> ||
                                 std::is_same_v<T, Expr::ClockRealtimeNs>) {
                constexpr bool is_mono = std::is_same_v<T, Expr::ClockMonotonicNs>;
                if (!require_x86_64_linux(is_mono ? "ClockMonotonicNs" : "ClockRealtimeNs")) {
                    return {};
                }
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::StructType* ts_ty = llvm::StructType::get(ctx_, {i64_ty, i64_ty});
                llvm::AllocaInst* ts_alloca =
                    create_entry_alloca(cur_fn, ts_ty, is_mono ? "clk.mono.ts" : "clk.real.ts");
                ts_alloca->setAlignment(llvm::Align(8));
                // Linux x86-64: CLOCK_REALTIME = 0, CLOCK_MONOTONIC = 1
                tag(builder_.CreateCall(
                    get_or_declare_clock_gettime(),
                    {llvm::ConstantInt::getSigned(i32_ty, is_mono ? 1 : 0), ts_alloca}));
                llvm::Value* sec_ptr =
                    tag(builder_.CreateStructGEP(ts_ty, ts_alloca, 0, "clk.sec.ptr"));
                llvm::Value* nsec_ptr =
                    tag(builder_.CreateStructGEP(ts_ty, ts_alloca, 1, "clk.nsec.ptr"));
                llvm::Value* sec = tag(builder_.CreateLoad(i64_ty, sec_ptr, "clk.sec"));
                llvm::Value* nsec = tag(builder_.CreateLoad(i64_ty, nsec_ptr, "clk.nsec"));
                llvm::Value* sec_ns = tag(builder_.CreateMul(
                    sec, llvm::ConstantInt::getSigned(i64_ty, 1000000000LL), "clk.sec_ns"));
                llvm::Value* total_ns = tag(builder_.CreateAdd(sec_ns, nsec, "clk.ns"));
                return TypedValue{total_ns, TelosType{TypeKind::I64}};
            } else if constexpr (std::is_same_v<T, Expr::VecNew>) {
                llvm::StructType* vty = lower_vec_type(node.elem_type);
                if (vty == nullptr) {
                    return {};
                }
                return finalize_rvalue(
                    llvm::ConstantAggregateZero::get(vty),
                    TelosType::make_vec(node.elem_type),
                    cur_fn,
                    allow_move,
                    "vec_new",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap>) {
                constexpr bool is_cap = std::is_same_v<T, Expr::VecCap>;
                if (!node.vec) {
                    set_error("Null vec operand in VecLen/VecCap");
                    return {};
                }
                PlacePtr vp = lower_place_ptr(*node.vec, cur_fn, scopes, depth + 1);
                if (vp.ptr == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                while ((vp.pointee_type.kind == TypeKind::Own ||
                        vp.pointee_type.kind == TypeKind::Ref ||
                        vp.pointee_type.kind == TypeKind::MutRef ||
                        vp.pointee_type.kind == TypeKind::Box ||
                        vp.pointee_type.kind == TypeKind::Arc) &&
                       vp.pointee_type.elem) {
                    if (vp.pointee_type.kind == TypeKind::Arc) {
                        llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                        ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                        if (layout.ctrl_ty == nullptr) return {};
                        vp.ptr = tag(builder_.CreateStructGEP(
                            layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                    } else if (vp.pointee_type.kind != TypeKind::Own) {
                        vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                    }
                    vp.pointee_type = *vp.pointee_type.elem;
                }
                if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                    set_error("VecLen/VecCap on non-Vec type: " + type_to_string(vp.pointee_type));
                    return {};
                }
                llvm::StructType* vty = lower_vec_type(*vp.pointee_type.elem);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Value* fld_ptr = tag(builder_.CreateStructGEP(
                    vty, vp.ptr, is_cap ? 2u : 1u, is_cap ? "vec.cap.ptr" : "vec.len.ptr"));
                llvm::Value* fld_val = tag(builder_.CreateLoad(
                    i64_ty, fld_ptr, is_cap ? "vec.cap" : "vec.len"));
                return TypedValue{fld_val, TelosType{TypeKind::I64}};
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                if (!node.vec || !node.value) {
                    set_error("Null operand in VecPush");
                    return {};
                }
                PlacePtr vp = lower_place_ptr(*node.vec, cur_fn, scopes, depth + 1);
                if (vp.ptr == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                while ((vp.pointee_type.kind == TypeKind::Own ||
                        vp.pointee_type.kind == TypeKind::Ref ||
                        vp.pointee_type.kind == TypeKind::MutRef ||
                        vp.pointee_type.kind == TypeKind::Box ||
                        vp.pointee_type.kind == TypeKind::Arc) &&
                       vp.pointee_type.elem) {
                    if (vp.pointee_type.kind == TypeKind::Arc) {
                        llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                        ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                        if (layout.ctrl_ty == nullptr) return {};
                        vp.ptr = tag(builder_.CreateStructGEP(
                            layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                    } else if (vp.pointee_type.kind != TypeKind::Own) {
                        vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                    }
                    vp.pointee_type = *vp.pointee_type.elem;
                }
                if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                    set_error("VecPush on non-Vec type: " + type_to_string(vp.pointee_type));
                    return {};
                }
                const TelosType elem_ty = *vp.pointee_type.elem;
                TypedValue vv = lower_expr(*node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (vv.val == nullptr) return {};
                llvm::StructType* vty = lower_vec_type(elem_ty);
                llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                const TelosType res_ty =
                    TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                llvm::StructType* rty =
                    lower_result_type(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                if (vty == nullptr || elem_mem_ty == nullptr || rty == nullptr) return {};

                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                const uint64_t elem_size = std::max<uint64_t>(
                    1u, llvm_mod_->getDataLayout().getTypeAllocSize(elem_mem_ty));
                llvm::Value* mem_val = to_mem_value(vv.val, elem_ty);

                llvm::AllocaInst* res_alloca = create_entry_alloca(cur_fn, rty, "vec_push.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                llvm::Value* data_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "vec.data.ptr"));
                llvm::Value* len_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 1, "vec.len.ptr"));
                llvm::Value* cap_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 2, "vec.cap.ptr"));
                llvm::Value* cur_len = tag(builder_.CreateLoad(i64_ty, len_fld, "vec.len"));
                llvm::Value* cur_cap = tag(builder_.CreateLoad(i64_ty, cap_fld, "vec.cap"));

                llvm::Value* need_grow = tag(builder_.CreateICmpSGE(cur_len, cur_cap, "vec.need_grow"));
                llvm::BasicBlock* grow_bb = llvm::BasicBlock::Create(ctx_, "vec.push.grow", cur_fn);
                llvm::BasicBlock* store_bb = llvm::BasicBlock::Create(ctx_, "vec.push.store", cur_fn);
                llvm::BasicBlock* oom_bb = llvm::BasicBlock::Create(ctx_, "vec.push.oom", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "vec.push.done", cur_fn);
                tag(builder_.CreateCondBr(need_grow, grow_bb, store_bb));

                builder_.SetInsertPoint(grow_bb);
                llvm::Value* is_zero = tag(builder_.CreateICmpEQ(
                    cur_cap, llvm::ConstantInt::getSigned(i64_ty, 0), "vec.cap.zero"));
                llvm::Value* doubled = tag(builder_.CreateMul(
                    cur_cap, llvm::ConstantInt::getSigned(i64_ty, 2), "vec.cap.2x"));
                llvm::Value* new_cap = tag(builder_.CreateSelect(
                    is_zero, llvm::ConstantInt::getSigned(i64_ty, 4), doubled, "vec.new_cap"));
                llvm::Value* new_bytes = tag(builder_.CreateMul(
                    new_cap, llvm::ConstantInt::get(i64_ty, elem_size), "vec.new_bytes"));
                llvm::Value* old_data = tag(builder_.CreateLoad(ptr_ty, data_fld, "vec.old_data"));
                llvm::Value* new_data = tag(builder_.CreateCall(
                    get_or_declare_realloc(), {old_data, new_bytes}, "vec.realloc"));
                llvm::Value* realloc_null = tag(builder_.CreateICmpEQ(
                    new_data, llvm::ConstantPointerNull::get(ptr_ty), "vec.realloc.null"));
                llvm::BasicBlock* grow_ok_bb =
                    llvm::BasicBlock::Create(ctx_, "vec.push.grow_ok", cur_fn);
                tag(builder_.CreateCondBr(realloc_null, oom_bb, grow_ok_bb));

                builder_.SetInsertPoint(grow_ok_bb);
                tag(builder_.CreateStore(new_data, data_fld));
                tag(builder_.CreateStore(new_cap, cap_fld));
                tag(builder_.CreateBr(store_bb));

                builder_.SetInsertPoint(store_bb);
                llvm::Value* live_data = tag(builder_.CreateLoad(ptr_ty, data_fld, "vec.live_data"));
                llvm::Value* slot_ptr = tag(builder_.CreateInBoundsGEP(
                    elem_mem_ty, live_data, cur_len, "vec.push.slot"));
                tag(builder_.CreateStore(mem_val, slot_ptr));
                llvm::Value* new_len = tag(builder_.CreateAdd(
                    cur_len, llvm::ConstantInt::getSigned(i64_ty, 1), "vec.new_len"));
                tag(builder_.CreateStore(new_len, len_fld));
                llvm::Value* ok_tag = tag(builder_.CreateStructGEP(rty, res_alloca, 0, "vec.ok.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag));
                llvm::Value* ok_pay = tag(builder_.CreateStructGEP(rty, res_alloca, 1, "vec.ok.pay"));
                tag(builder_.CreateStore(new_len, ok_pay));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(oom_bb);
                if (type_needs_drop(elem_ty)) {
                    llvm::AllocaInst* drop_tmp =
                        create_entry_alloca(cur_fn, elem_mem_ty, "vec.push.oom.drop");
                    tag(builder_.CreateStore(mem_val, drop_tmp));
                    emit_drop_value(drop_tmp, elem_ty, cur_fn, 0);
                }
                llvm::Value* err_tag = tag(builder_.CreateStructGEP(rty, res_alloca, 0, "vec.err.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag));
                llvm::Value* err_pay = tag(builder_.CreateStructGEP(rty, res_alloca, 1, "vec.err.pay"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, -12), err_pay));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return TypedValue{
                    tag(builder_.CreateLoad(rty, res_alloca, "vec_push")), res_ty};
            } else if constexpr (std::is_same_v<T, Expr::VecPop>) {
                if (!node.vec) {
                    set_error("Null vec operand in VecPop");
                    return {};
                }
                PlacePtr vp = lower_place_ptr(*node.vec, cur_fn, scopes, depth + 1);
                if (vp.ptr == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                while ((vp.pointee_type.kind == TypeKind::Own ||
                        vp.pointee_type.kind == TypeKind::Ref ||
                        vp.pointee_type.kind == TypeKind::MutRef ||
                        vp.pointee_type.kind == TypeKind::Box ||
                        vp.pointee_type.kind == TypeKind::Arc) &&
                       vp.pointee_type.elem) {
                    if (vp.pointee_type.kind == TypeKind::Arc) {
                        llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                        ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                        if (layout.ctrl_ty == nullptr) return {};
                        vp.ptr = tag(builder_.CreateStructGEP(
                            layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                    } else if (vp.pointee_type.kind != TypeKind::Own) {
                        vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                    }
                    vp.pointee_type = *vp.pointee_type.elem;
                }
                if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                    set_error("VecPop on non-Vec type: " + type_to_string(vp.pointee_type));
                    return {};
                }
                const TelosType elem_ty = *vp.pointee_type.elem;
                const TelosType err_ty{TypeKind::I32};
                const TelosType res_ty = TelosType::make_result(elem_ty, err_ty);
                llvm::StructType* vty = lower_vec_type(elem_ty);
                llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                llvm::StructType* rty = lower_result_type(elem_ty, err_ty);
                if (vty == nullptr || elem_mem_ty == nullptr || rty == nullptr) return {};

                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::AllocaInst* res_alloca = create_entry_alloca(cur_fn, rty, "vec_pop.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                llvm::Value* data_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "vec.data.ptr"));
                llvm::Value* len_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 1, "vec.len.ptr"));
                llvm::Value* cur_len = tag(builder_.CreateLoad(i64_ty, len_fld, "vec.len"));
                llvm::Value* is_empty = tag(builder_.CreateICmpSLE(
                    cur_len, llvm::ConstantInt::getSigned(i64_ty, 0), "vec.empty"));

                llvm::BasicBlock* empty_bb = llvm::BasicBlock::Create(ctx_, "vec.pop.empty", cur_fn);
                llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "vec.pop.ok", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "vec.pop.done", cur_fn);
                tag(builder_.CreateCondBr(is_empty, empty_bb, ok_bb));

                builder_.SetInsertPoint(empty_bb);
                llvm::Value* err_tag = tag(builder_.CreateStructGEP(rty, res_alloca, 0, "vec.err.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag));
                llvm::Value* err_pay = tag(builder_.CreateStructGEP(rty, res_alloca, 1, "vec.err.pay"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, -1), err_pay));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(ok_bb);
                llvm::Value* new_len = tag(builder_.CreateSub(
                    cur_len, llvm::ConstantInt::getSigned(i64_ty, 1), "vec.pop.idx"));
                tag(builder_.CreateStore(new_len, len_fld));
                llvm::Value* data_ptr = tag(builder_.CreateLoad(ptr_ty, data_fld, "vec.data"));
                llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                    elem_mem_ty, data_ptr, new_len, "vec.pop.elem.ptr"));
                llvm::Value* elem_val = tag(builder_.CreateLoad(elem_mem_ty, elem_ptr, "vec.pop.elem"));
                llvm::Value* ok_tag = tag(builder_.CreateStructGEP(rty, res_alloca, 0, "vec.ok.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag));
                llvm::Value* ok_pay = tag(builder_.CreateStructGEP(rty, res_alloca, 1, "vec.ok.pay"));
                tag(builder_.CreateStore(elem_val, ok_pay));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return finalize_rvalue(
                    tag(builder_.CreateLoad(rty, res_alloca, "vec_pop")),
                    res_ty,
                    cur_fn,
                    allow_move,
                    "vec_pop",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::VecGet> ||
                                 std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut>) {
                if (!node.vec || !node.index) {
                    set_error("Null operand in VecGet/VecBorrow/VecBorrowMut");
                    return {};
                }
                PlacePtr vp = lower_place_ptr(*node.vec, cur_fn, scopes, depth + 1);
                if (vp.ptr == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                while ((vp.pointee_type.kind == TypeKind::Own ||
                        vp.pointee_type.kind == TypeKind::Ref ||
                        vp.pointee_type.kind == TypeKind::MutRef ||
                        vp.pointee_type.kind == TypeKind::Box ||
                        vp.pointee_type.kind == TypeKind::Arc) &&
                       vp.pointee_type.elem) {
                    if (vp.pointee_type.kind == TypeKind::Arc) {
                        llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                        ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                        if (layout.ctrl_ty == nullptr) return {};
                        vp.ptr = tag(builder_.CreateStructGEP(
                            layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                    } else if (vp.pointee_type.kind != TypeKind::Own) {
                        vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                    }
                    vp.pointee_type = *vp.pointee_type.elem;
                }
                if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                    set_error("VecGet/Borrow on non-Vec type: " + type_to_string(vp.pointee_type));
                    return {};
                }
                TypedValue iv = lower_expr(*node.index, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (iv.val == nullptr) return {};
                const TelosType elem_ty = *vp.pointee_type.elem;
                llvm::StructType* vty = lower_vec_type(elem_ty);
                llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                if (vty == nullptr || elem_mem_ty == nullptr) return {};
                llvm::Value* data_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "vec.data.ptr"));
                llvm::Value* data_ptr = tag(builder_.CreateLoad(ptr_ty, data_fld, "vec.data"));
                llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                    elem_mem_ty, data_ptr, iv.val, "vec.elem.ptr"));
                if constexpr (std::is_same_v<T, Expr::VecGet>) {
                    llvm::Value* raw_val = tag(builder_.CreateLoad(elem_mem_ty, elem_ptr, "vec.get"));
                    return TypedValue{from_mem_value(raw_val, elem_ty), elem_ty};
                } else {
                    TypedValue tv;
                    tv.val = elem_ptr;
                    tv.type = std::is_same_v<T, Expr::VecBorrowMut>
                                  ? TelosType::make_mut_ref(elem_ty)
                                  : TelosType::make_ref(elem_ty);
                    tv.place_ptr = elem_ptr;
                    tv.rooted_in_borrow = true;
                    return tv;
                }
            } else if constexpr (std::is_same_v<T, Expr::VecRemove>) {
                if (!node.vec || !node.index) {
                    set_error("Null operand in VecRemove");
                    return {};
                }
                PlacePtr vp = lower_place_ptr(*node.vec, cur_fn, scopes, depth + 1);
                if (vp.ptr == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                while ((vp.pointee_type.kind == TypeKind::Own ||
                        vp.pointee_type.kind == TypeKind::Ref ||
                        vp.pointee_type.kind == TypeKind::MutRef ||
                        vp.pointee_type.kind == TypeKind::Box ||
                        vp.pointee_type.kind == TypeKind::Arc) &&
                       vp.pointee_type.elem) {
                    if (vp.pointee_type.kind == TypeKind::Arc) {
                        llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                        ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                        if (layout.ctrl_ty == nullptr) return {};
                        vp.ptr = tag(builder_.CreateStructGEP(
                            layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                    } else if (vp.pointee_type.kind != TypeKind::Own) {
                        vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                    }
                    vp.pointee_type = *vp.pointee_type.elem;
                }
                if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                    set_error("VecRemove on non-Vec type: " + type_to_string(vp.pointee_type));
                    return {};
                }
                TypedValue iv = lower_expr(*node.index, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (iv.val == nullptr) return {};
                const TelosType elem_ty = *vp.pointee_type.elem;
                const TelosType err_ty{TypeKind::I32};
                const TelosType res_ty = TelosType::make_result(elem_ty, err_ty);
                llvm::StructType* vty = lower_vec_type(elem_ty);
                llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                llvm::StructType* rty = lower_result_type(elem_ty, err_ty);
                if (vty == nullptr || elem_mem_ty == nullptr || rty == nullptr) return {};

                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                const uint64_t elem_size = std::max<uint64_t>(
                    1u, llvm_mod_->getDataLayout().getTypeAllocSize(elem_mem_ty));
                llvm::AllocaInst* res_alloca = create_entry_alloca(cur_fn, rty, "vec_rem.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                llvm::Value* data_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "vec.data.ptr"));
                llvm::Value* len_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 1, "vec.len.ptr"));
                llvm::Value* cur_len = tag(builder_.CreateLoad(i64_ty, len_fld, "vec.len"));
                llvm::Value* idx_neg = tag(builder_.CreateICmpSLT(
                    iv.val, llvm::ConstantInt::getSigned(i64_ty, 0), "vec.rem.neg"));
                llvm::Value* idx_oob = tag(builder_.CreateICmpSGE(iv.val, cur_len, "vec.rem.oob"));
                llvm::Value* bad_idx = tag(builder_.CreateOr(idx_neg, idx_oob, "vec.rem.bad"));

                llvm::BasicBlock* oob_bb = llvm::BasicBlock::Create(ctx_, "vec.rem.oob", cur_fn);
                llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "vec.rem.ok", cur_fn);
                llvm::BasicBlock* shift_bb = llvm::BasicBlock::Create(ctx_, "vec.rem.shift", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "vec.rem.done", cur_fn);
                tag(builder_.CreateCondBr(bad_idx, oob_bb, ok_bb));

                builder_.SetInsertPoint(oob_bb);
                llvm::Value* err_tag = tag(builder_.CreateStructGEP(rty, res_alloca, 0, "vec.err.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag));
                llvm::Value* err_pay = tag(builder_.CreateStructGEP(rty, res_alloca, 1, "vec.err.pay"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, -1), err_pay));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(ok_bb);
                llvm::Value* data_ptr = tag(builder_.CreateLoad(ptr_ty, data_fld, "vec.data"));
                llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                    elem_mem_ty, data_ptr, iv.val, "vec.rem.elem.ptr"));
                llvm::Value* elem_val = tag(builder_.CreateLoad(elem_mem_ty, elem_ptr, "vec.rem.elem"));
                llvm::Value* ok_tag = tag(builder_.CreateStructGEP(rty, res_alloca, 0, "vec.ok.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag));
                llvm::Value* ok_pay = tag(builder_.CreateStructGEP(rty, res_alloca, 1, "vec.ok.pay"));
                tag(builder_.CreateStore(elem_val, ok_pay));
                llvm::Value* new_len = tag(builder_.CreateSub(
                    cur_len, llvm::ConstantInt::getSigned(i64_ty, 1), "vec.rem.new_len"));
                tag(builder_.CreateStore(new_len, len_fld));
                llvm::Value* tail_cnt = tag(builder_.CreateSub(new_len, iv.val, "vec.rem.tail"));
                llvm::Value* has_tail = tag(builder_.CreateICmpSGT(
                    tail_cnt, llvm::ConstantInt::getSigned(i64_ty, 0), "vec.rem.has_tail"));
                tag(builder_.CreateCondBr(has_tail, shift_bb, done_bb));

                builder_.SetInsertPoint(shift_bb);
                llvm::Value* next_idx = tag(builder_.CreateAdd(
                    iv.val, llvm::ConstantInt::getSigned(i64_ty, 1), "vec.rem.next_idx"));
                llvm::Value* src_ptr = tag(builder_.CreateInBoundsGEP(
                    elem_mem_ty, data_ptr, next_idx, "vec.rem.src"));
                llvm::Value* move_bytes = tag(builder_.CreateMul(
                    tail_cnt, llvm::ConstantInt::get(i64_ty, elem_size), "vec.rem.bytes"));
                tag(builder_.CreateCall(
                    get_or_declare_memmove(), {elem_ptr, src_ptr, move_bytes}));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return finalize_rvalue(
                    tag(builder_.CreateLoad(rty, res_alloca, "vec_remove")),
                    res_ty,
                    cur_fn,
                    allow_move,
                    "vec_remove",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                constexpr bool is_mut = std::is_same_v<T, Expr::VecAsMutSlice>;
                if (!node.vec) {
                    set_error("Null vec operand in VecAsSlice/VecAsMutSlice");
                    return {};
                }
                PlacePtr vp = lower_place_ptr(*node.vec, cur_fn, scopes, depth + 1);
                if (vp.ptr == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                while ((vp.pointee_type.kind == TypeKind::Own ||
                        vp.pointee_type.kind == TypeKind::Ref ||
                        vp.pointee_type.kind == TypeKind::MutRef ||
                        vp.pointee_type.kind == TypeKind::Box ||
                        vp.pointee_type.kind == TypeKind::Arc) &&
                       vp.pointee_type.elem) {
                    if (vp.pointee_type.kind == TypeKind::Arc) {
                        llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                        ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                        if (layout.ctrl_ty == nullptr) return {};
                        vp.ptr = tag(builder_.CreateStructGEP(
                            layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                    } else if (vp.pointee_type.kind != TypeKind::Own) {
                        vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                    }
                    vp.pointee_type = *vp.pointee_type.elem;
                }
                if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                    set_error("VecAsSlice on non-Vec type: " + type_to_string(vp.pointee_type));
                    return {};
                }
                const TelosType elem_ty = *vp.pointee_type.elem;
                llvm::StructType* vty = lower_vec_type(elem_ty);
                llvm::StructType* sty = is_mut ? lower_mut_slice_type(elem_ty) : lower_slice_type(elem_ty);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Value* data_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "vec.data.ptr"));
                llvm::Value* len_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 1, "vec.len.ptr"));
                llvm::Value* data_ptr = tag(builder_.CreateLoad(ptr_ty, data_fld, "vec.data"));
                llvm::Value* len_val = tag(builder_.CreateLoad(i64_ty, len_fld, "vec.len"));
                llvm::Value* s = llvm::PoisonValue::get(sty);
                s = tag(builder_.CreateInsertValue(s, data_ptr, {0}, "vec.slice.data"));
                s = tag(builder_.CreateInsertValue(s, len_val, {1}, "vec.slice.len"));
                return TypedValue{
                    s, is_mut ? TelosType::make_mut_slice(elem_ty) : TelosType::make_slice(elem_ty)};
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                if (!node.value || !node.drop_fn) {
                    set_error("Null operand in ArcNewWithDrop during LLVM lowering");
                    return {};
                }
                TypedValue vv =
                    lower_expr(*node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (vv.val == nullptr) return {};
                TypedValue dfv =
                    lower_expr(*node.drop_fn, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (dfv.val == nullptr) return {};
                ArcCtrlLayout layout = lower_arc_ctrl_type(node.elem_type);
                if (layout.ctrl_ty == nullptr) return {};
                const TelosType arc_ty = TelosType::make_arc(node.elem_type);
                const TelosType err_ty{TypeKind::I32};
                llvm::StructType* rty = lower_result_type(arc_ty, err_ty);
                if (rty == nullptr) return {};
                const llvm::DataLayout& dl = llvm_mod_->getDataLayout();
                const uint64_t alloc_bytes =
                    std::max<uint64_t>(16u, dl.getTypeAllocSize(layout.ctrl_ty));
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Value* mem_val = to_mem_value(vv.val, node.elem_type);

                llvm::Value* ctrl_ptr = nullptr;
                llvm::Value* alloc_failed = nullptr;
                if (layout.align > 16u) {
                    llvm::AllocaInst* out_slot =
                        create_entry_alloca(cur_fn, ptr_ty, "arcd.aligned_out");
                    tag(builder_.CreateStore(llvm::ConstantPointerNull::get(ptr_ty), out_slot));
                    llvm::Value* rc = tag(builder_.CreateCall(
                        get_or_declare_posix_memalign(),
                        {out_slot,
                         llvm::ConstantInt::get(i64_ty, layout.align),
                         llvm::ConstantInt::get(i64_ty, alloc_bytes)},
                        "arcd.memalign"));
                    ctrl_ptr = tag(builder_.CreateLoad(ptr_ty, out_slot, "arcd.ctrl"));
                    llvm::Value* bad_rc = tag(builder_.CreateICmpNE(
                        rc, llvm::ConstantInt::getSigned(i32_ty, 0), "arcd.rc.err"));
                    llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                        ctrl_ptr, llvm::ConstantPointerNull::get(ptr_ty), "arcd.isnull"));
                    alloc_failed = tag(builder_.CreateOr(bad_rc, is_null, "arcd.fail"));
                } else {
                    ctrl_ptr = tag(builder_.CreateCall(
                        get_or_declare_malloc(),
                        {llvm::ConstantInt::get(i64_ty, alloc_bytes)},
                        "arcd.ctrl"));
                    alloc_failed = tag(builder_.CreateICmpEQ(
                        ctrl_ptr, llvm::ConstantPointerNull::get(ptr_ty), "arcd.isnull"));
                }

                llvm::AllocaInst* res_alloca =
                    create_entry_alloca(cur_fn, rty, "arc_new_drop.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));

                llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "arcd.ok", cur_fn);
                llvm::BasicBlock* err_bb = llvm::BasicBlock::Create(ctx_, "arcd.err", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "arcd.done", cur_fn);
                tag(builder_.CreateCondBr(alloc_failed, err_bb, ok_bb));

                builder_.SetInsertPoint(ok_bb);
                llvm::Value* cnt_ptr =
                    tag(builder_.CreateStructGEP(layout.ctrl_ty, ctrl_ptr, 0, "arcd.cnt.ptr"));
                tag(builder_.CreateStore(llvm::ConstantInt::get(i64_ty, 1), cnt_ptr));
                llvm::Value* hook_ptr =
                    tag(builder_.CreateStructGEP(layout.ctrl_ty, ctrl_ptr, 1, "arcd.hook.ptr"));
                tag(builder_.CreateStore(dfv.val, hook_ptr));
                llvm::Value* pay_ptr = tag(builder_.CreateStructGEP(
                    layout.ctrl_ty, ctrl_ptr, layout.payload_idx, "arcd.payload.ptr"));
                tag(builder_.CreateStore(mem_val, pay_ptr));
                llvm::Value* ok_tag_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 0, "arcd.ok.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0), ok_tag_ptr));
                llvm::Value* ok_pay_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 1, "arcd.ok.payload"));
                tag(builder_.CreateStore(ctrl_ptr, ok_pay_ptr));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(err_bb);
                if (type_needs_drop(node.elem_type)) {
                    llvm::AllocaInst* drop_tmp = create_entry_alloca(
                        cur_fn, lower_mem_type(node.elem_type), "arcd.oom.drop");
                    tag(builder_.CreateStore(mem_val, drop_tmp));
                    emit_drop_value(drop_tmp, node.elem_type, cur_fn, 0);
                }
                llvm::Value* err_tag_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 0, "arcd.err.tag"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1), err_tag_ptr));
                llvm::Value* err_pay_ptr =
                    tag(builder_.CreateStructGEP(rty, res_alloca, 1, "arcd.err.payload"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, -12), err_pay_ptr));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return finalize_rvalue(
                    tag(builder_.CreateLoad(rty, res_alloca, "arc_new_with_drop")),
                    TelosType::make_result(arc_ty, err_ty),
                    cur_fn,
                    allow_move,
                    "arc_new_with_drop",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                if (!node.arc) {
                    set_error("Null arc operand in ArcIntoRaw");
                    return {};
                }
                TypedValue av =
                    lower_expr(*node.arc, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (av.val == nullptr) return {};
                return TypedValue{av.val, TelosType::make_handle(node.tag)};
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw>) {
                if (!node.raw) {
                    set_error("Null raw handle in ArcFromRaw");
                    return {};
                }
                TypedValue rv =
                    lower_expr(*node.raw, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (rv.val == nullptr) return {};
                return finalize_rvalue(
                    rv.val,
                    TelosType::make_arc(node.elem_type),
                    cur_fn,
                    allow_move,
                    "arc_from_raw",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                if (!node.raw) {
                    set_error("Null raw handle in ArcBorrowRaw");
                    return {};
                }
                TypedValue rv =
                    lower_expr(*node.raw, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (rv.val == nullptr) return {};
                ArcCtrlLayout layout = lower_arc_ctrl_type(node.elem_type);
                if (layout.ctrl_ty == nullptr) return {};
                llvm::Value* pay_ptr = tag(builder_.CreateStructGEP(
                    layout.ctrl_ty, rv.val, layout.payload_idx, "arc_borrow_raw.ptr"));
                TypedValue tv;
                tv.val = pay_ptr;
                tv.type = TelosType::make_ref(node.elem_type);
                tv.place_ptr = pay_ptr;
                tv.rooted_in_borrow = true;
                return tv;
            } else if constexpr (std::is_same_v<T, Expr::ArcCloneRaw>) {
                if (!node.raw) {
                    set_error("Null raw handle in ArcCloneRaw");
                    return {};
                }
                TypedValue rv =
                    lower_expr(*node.raw, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (rv.val == nullptr) return {};
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::AtomicRMWInst* rmw = builder_.CreateAtomicRMW(
                    llvm::AtomicRMWInst::Add,
                    rv.val,
                    llvm::ConstantInt::get(i64_ty, 1),
                    llvm::Align(8),
                    llvm::AtomicOrdering::Monotonic);
                rmw->setName("arc.clone_raw.prev");
                tag(rmw);
                return finalize_rvalue(
                    rv.val,
                    TelosType::make_arc(node.elem_type),
                    cur_fn,
                    allow_move,
                    "arc_clone_raw",
                    scopes.size() - 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                if (!node.target || !node.delta) {
                    set_error("Null operand in AtomicFetchSub during LLVM lowering");
                    return {};
                }
                SyncTarget tgt = lower_atomic_ptr(*node.target, cur_fn, scopes, depth + 1);
                if (tgt.ptr == nullptr) return {};
                TypedValue dv =
                    lower_expr(*node.delta, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (dv.val == nullptr) return {};
                llvm::Type* mem_ty = lower_mem_type(tgt.elem_type);
                if (mem_ty == nullptr) return {};
                const uint64_t sz =
                    std::max<uint64_t>(1u, llvm_mod_->getDataLayout().getTypeAllocSize(mem_ty));
                llvm::AtomicRMWInst* rmw = builder_.CreateAtomicRMW(
                    llvm::AtomicRMWInst::Sub,
                    tgt.ptr,
                    dv.val,
                    llvm::Align(sz),
                    to_llvm_ordering(node.order));
                rmw->setName("atomic_fsub");
                tag(rmw);
                return TypedValue{rmw, std::move(tgt.elem_type)};
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                if (!node.target || !node.value) {
                    set_error("Null operand in AtomicSwap during LLVM lowering");
                    return {};
                }
                SyncTarget tgt = lower_atomic_ptr(*node.target, cur_fn, scopes, depth + 1);
                if (tgt.ptr == nullptr) return {};
                TypedValue vv =
                    lower_expr(*node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (vv.val == nullptr) return {};
                llvm::Type* mem_ty = lower_mem_type(tgt.elem_type);
                if (mem_ty == nullptr) return {};
                const uint64_t sz =
                    std::max<uint64_t>(1u, llvm_mod_->getDataLayout().getTypeAllocSize(mem_ty));
                llvm::AtomicRMWInst* rmw = builder_.CreateAtomicRMW(
                    llvm::AtomicRMWInst::Xchg,
                    tgt.ptr,
                    to_mem_value(vv.val, tgt.elem_type),
                    llvm::Align(sz),
                    to_llvm_ordering(node.order));
                rmw->setName("atomic_swap");
                tag(rmw);
                return TypedValue{from_mem_value(rmw, tgt.elem_type), std::move(tgt.elem_type)};
            } else if constexpr (std::is_same_v<T, Expr::HandleNull>) {
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                return TypedValue{
                    llvm::ConstantPointerNull::get(ptr_ty), TelosType::make_handle(node.tag)};
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                if (!node.operand) {
                    set_error("Null operand in HandleIsNull");
                    return {};
                }
                TypedValue ov =
                    lower_expr(*node.operand, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (ov.val == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                    ov.val, llvm::ConstantPointerNull::get(ptr_ty), "handle.is_null"));
                return TypedValue{is_null, TelosType{TypeKind::Bool}};
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> ||
                                 std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                constexpr bool is_mut = std::is_same_v<T, Expr::RawPtrAsMutSlice>;
                if (!node.ptr || !node.len) {
                    set_error("Null operand in RawPtrAsSlice/RawPtrAsMutSlice");
                    return {};
                }
                TypedValue pv =
                    lower_expr(*node.ptr, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (pv.val == nullptr) return {};
                TypedValue lv =
                    lower_expr(*node.len, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (lv.val == nullptr) return {};
                const TelosType u8_ty{TypeKind::U8};
                llvm::StructType* sty = is_mut ? lower_mut_slice_type(u8_ty) : lower_slice_type(u8_ty);
                llvm::Value* s = llvm::PoisonValue::get(sty);
                s = tag(builder_.CreateInsertValue(s, pv.val, {0}, "raw.slice.ptr"));
                s = tag(builder_.CreateInsertValue(s, lv.val, {1}, "raw.slice.len"));
                return TypedValue{
                    s, is_mut ? TelosType::make_mut_slice(u8_ty) : TelosType::make_slice(u8_ty)};
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                if (!node.slice) {
                    set_error("Null slice operand in SliceAsRawPtr");
                    return {};
                }
                TypedValue sv =
                    lower_expr(*node.slice, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (sv.val == nullptr) return {};
                const TelosType* elem_ty = nullptr;
                llvm::Value* sb_val = load_slice_or_buf_value(sv, elem_ty, "SliceAsRawPtr");
                if (sb_val == nullptr) return {};
                llvm::Value* data_ptr =
                    tag(builder_.CreateExtractValue(sb_val, {0}, "slice.raw_ptr"));
                return TypedValue{data_ptr, TelosType::make_handle("RawBuf")};
            } else if constexpr (std::is_same_v<T, Expr::OsErrnoGet>) {
                if (!require_x86_64_linux("OsErrnoGet")) return {};
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Value* eptr = tag(builder_.CreateCall(
                    get_or_declare_errno_location(), {}, "errno.ptr"));
                llvm::Value* eval = tag(builder_.CreateLoad(i32_ty, eptr, "errno.val"));
                return TypedValue{eval, TelosType{TypeKind::I32}};
            } else if constexpr (std::is_same_v<T, Expr::CpuCount>) {
                if (!require_x86_64_linux("CpuCount")) return {};
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                // Linux glibc _SC_NPROCESSORS_ONLN = 84
                llvm::Value* raw = tag(builder_.CreateCall(
                    get_or_declare_sysconf(),
                    {llvm::ConstantInt::getSigned(i32_ty, 84)},
                    "cpu.raw"));
                llvm::Value* valid = tag(builder_.CreateICmpSGT(
                    raw, llvm::ConstantInt::getSigned(i64_ty, 0), "cpu.valid"));
                llvm::Value* clamped = tag(builder_.CreateSelect(
                    valid, raw, llvm::ConstantInt::getSigned(i64_ty, 1), "cpu.clamped"));
                llvm::Value* res = tag(builder_.CreateTrunc(clamped, i32_ty, "cpu.u32"));
                return TypedValue{res, TelosType{TypeKind::U32}};
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                if (!node.align || !node.size) {
                    set_error("Null operand in AlignedAllocBytes");
                    return {};
                }
                TypedValue av =
                    lower_expr(*node.align, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (av.val == nullptr) return {};
                TypedValue sv =
                    lower_expr(*node.size, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (sv.val == nullptr) return {};
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                // posix_memalign requires alignment >= sizeof(void*) (8) and power of 2.
                llvm::Value* min_align = llvm::ConstantInt::get(i64_ty, 8);
                llvm::Value* align_lt = tag(builder_.CreateICmpULT(av.val, min_align, "al.lt8"));
                llvm::Value* eff_align =
                    tag(builder_.CreateSelect(align_lt, min_align, av.val, "al.eff"));
                llvm::Value* zero_sz = tag(builder_.CreateICmpEQ(
                    sv.val, llvm::ConstantInt::get(i64_ty, 0), "al.sz0"));
                llvm::Value* eff_sz = tag(builder_.CreateSelect(
                    zero_sz, llvm::ConstantInt::get(i64_ty, 1), sv.val, "al.eff_sz"));
                llvm::AllocaInst* out_slot =
                    create_entry_alloca(cur_fn, ptr_ty, "aligned_alloc.out");
                tag(builder_.CreateStore(llvm::ConstantPointerNull::get(ptr_ty), out_slot));
                llvm::Value* rc = tag(builder_.CreateCall(
                    get_or_declare_posix_memalign(),
                    {out_slot, eff_align, eff_sz},
                    "aligned_alloc.rc"));
                llvm::Value* out_ptr = tag(builder_.CreateLoad(ptr_ty, out_slot, "aligned_alloc.ptr"));
                llvm::Value* ok = tag(builder_.CreateICmpEQ(
                    rc, llvm::ConstantInt::getSigned(i32_ty, 0), "aligned_alloc.ok"));
                llvm::Value* final_ptr = tag(builder_.CreateSelect(
                    ok, out_ptr, llvm::ConstantPointerNull::get(ptr_ty), "aligned_alloc.res"));
                return TypedValue{final_ptr, TelosType::make_handle("RawBuf")};
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                if (!node.operand) { set_error("Null operand in StrzAsSlice"); return {}; }
                TypedValue ov = lower_expr(*node.operand, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (ov.val == nullptr) return {};
                llvm::Value* slen = tag(builder_.CreateCall(get_or_declare_strlen(), {ov.val}, "strz.len"));
                const TelosType u8_ty{TypeKind::U8};
                llvm::StructType* sty = lower_slice_type(u8_ty);
                llvm::Value* s = llvm::PoisonValue::get(sty);
                s = tag(builder_.CreateInsertValue(s, ov.val, {0}, "strz.slice.ptr"));
                s = tag(builder_.CreateInsertValue(s, slen, {1}, "strz.slice.len"));
                return TypedValue{s, TelosType::make_slice(u8_ty)};
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                if (!node.a || !node.b) { set_error("Null operand in SliceCmp"); return {}; }
                TypedValue av = lower_expr(*node.a, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (av.val == nullptr) return {};
                TypedValue bv = lower_expr(*node.b, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (bv.val == nullptr) return {};
                const TelosType* ea = nullptr;
                const TelosType* eb = nullptr;
                llvm::Value* sa = load_slice_or_buf_value(av, ea, "SliceCmp");
                llvm::Value* sb = load_slice_or_buf_value(bv, eb, "SliceCmp");
                if (sa == nullptr || sb == nullptr) return {};
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Value* ap = tag(builder_.CreateExtractValue(sa, {0}, "scmp.ap"));
                llvm::Value* al = tag(builder_.CreateExtractValue(sa, {1}, "scmp.al"));
                llvm::Value* bp = tag(builder_.CreateExtractValue(sb, {0}, "scmp.bp"));
                llvm::Value* bl = tag(builder_.CreateExtractValue(sb, {1}, "scmp.bl"));
                llvm::Value* a_lt_b = tag(builder_.CreateICmpSLT(al, bl, "scmp.altb"));
                llvm::Value* min_len = tag(builder_.CreateSelect(a_lt_b, al, bl, "scmp.min"));
                llvm::Value* has_bytes = tag(builder_.CreateICmpSGT(
                    min_len, llvm::ConstantInt::getSigned(i64_ty, 0), "scmp.nonempty"));
                llvm::BasicBlock* cmp_bb = llvm::BasicBlock::Create(ctx_, "scmp.memcmp", cur_fn);
                llvm::BasicBlock* len_bb = llvm::BasicBlock::Create(ctx_, "scmp.len", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "scmp.done", cur_fn);
                llvm::AllocaInst* res_slot = create_entry_alloca(cur_fn, i32_ty, "scmp.res");
                tag(builder_.CreateCondBr(has_bytes, cmp_bb, len_bb));

                builder_.SetInsertPoint(cmp_bb);
                llvm::Value* mc = tag(builder_.CreateCall(
                    get_or_declare_memcmp(), {ap, bp, min_len}, "scmp.mc"));
                llvm::Value* mc_zero = tag(builder_.CreateICmpEQ(
                    mc, llvm::ConstantInt::getSigned(i32_ty, 0), "scmp.eq0"));
                llvm::BasicBlock* diff_bb = llvm::BasicBlock::Create(ctx_, "scmp.diff", cur_fn);
                tag(builder_.CreateCondBr(mc_zero, len_bb, diff_bb));

                builder_.SetInsertPoint(diff_bb);
                llvm::Value* mc_neg = tag(builder_.CreateICmpSLT(
                    mc, llvm::ConstantInt::getSigned(i32_ty, 0), "scmp.neg"));
                llvm::Value* norm_mc = tag(builder_.CreateSelect(
                    mc_neg, llvm::ConstantInt::getSigned(i32_ty, -1),
                    llvm::ConstantInt::getSigned(i32_ty, 1), "scmp.norm"));
                tag(builder_.CreateStore(norm_mc, res_slot));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(len_bb);
                llvm::Value* a_gt_b = tag(builder_.CreateICmpSGT(al, bl, "scmp.agtb"));
                llvm::Value* gt_or_eq = tag(builder_.CreateSelect(
                    a_gt_b, llvm::ConstantInt::getSigned(i32_ty, 1),
                    llvm::ConstantInt::getSigned(i32_ty, 0), "scmp.gteq"));
                llvm::Value* len_res = tag(builder_.CreateSelect(
                    a_lt_b, llvm::ConstantInt::getSigned(i32_ty, -1), gt_or_eq, "scmp.lres"));
                tag(builder_.CreateStore(len_res, res_slot));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return TypedValue{tag(builder_.CreateLoad(i32_ty, res_slot, "slice_cmp")),
                                  TelosType{TypeKind::I32}};
            } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                if (!node.a || !node.b) { set_error("Null operand in SliceEq"); return {}; }
                TypedValue av = lower_expr(*node.a, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (av.val == nullptr) return {};
                TypedValue bv = lower_expr(*node.b, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (bv.val == nullptr) return {};
                const TelosType* ea = nullptr;
                const TelosType* eb = nullptr;
                llvm::Value* sa = load_slice_or_buf_value(av, ea, "SliceEq");
                llvm::Value* sb = load_slice_or_buf_value(bv, eb, "SliceEq");
                if (sa == nullptr || sb == nullptr) return {};
                llvm::Type* i1_ty = llvm::Type::getInt1Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Value* ap = tag(builder_.CreateExtractValue(sa, {0}, "seq.ap"));
                llvm::Value* al = tag(builder_.CreateExtractValue(sa, {1}, "seq.al"));
                llvm::Value* bp = tag(builder_.CreateExtractValue(sb, {0}, "seq.bp"));
                llvm::Value* bl = tag(builder_.CreateExtractValue(sb, {1}, "seq.bl"));
                llvm::AllocaInst* res_slot = create_entry_alloca(cur_fn, i1_ty, "seq.res");
                tag(builder_.CreateStore(llvm::ConstantInt::getFalse(ctx_), res_slot));
                llvm::Value* same_len = tag(builder_.CreateICmpEQ(al, bl, "seq.samelen"));
                llvm::BasicBlock* chk_empty = llvm::BasicBlock::Create(ctx_, "seq.empty", cur_fn);
                llvm::BasicBlock* set_true = llvm::BasicBlock::Create(ctx_, "seq.true", cur_fn);
                llvm::BasicBlock* cmp_bb = llvm::BasicBlock::Create(ctx_, "seq.memcmp", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "seq.done", cur_fn);
                tag(builder_.CreateCondBr(same_len, chk_empty, done_bb));

                builder_.SetInsertPoint(chk_empty);
                llvm::Value* is_zero = tag(builder_.CreateICmpEQ(
                    al, llvm::ConstantInt::getSigned(i64_ty, 0), "seq.zero"));
                tag(builder_.CreateCondBr(is_zero, set_true, cmp_bb));

                builder_.SetInsertPoint(set_true);
                tag(builder_.CreateStore(llvm::ConstantInt::getTrue(ctx_), res_slot));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(cmp_bb);
                llvm::Value* mc = tag(builder_.CreateCall(
                    get_or_declare_memcmp(), {ap, bp, al}, "seq.mc"));
                llvm::Value* is_eq = tag(builder_.CreateICmpEQ(
                    mc, llvm::ConstantInt::getSigned(i32_ty, 0), "seq.eq"));
                tag(builder_.CreateStore(is_eq, res_slot));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return TypedValue{tag(builder_.CreateLoad(i1_ty, res_slot, "slice_eq")),
                                  TelosType{TypeKind::Bool}};
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (!node.slice || !node.needle) { set_error("Null operand in SliceFindByte"); return {}; }
                TypedValue sv = lower_expr(*node.slice, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (sv.val == nullptr) return {};
                TypedValue nv = lower_expr(*node.needle, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (nv.val == nullptr) return {};
                const TelosType* elem_ty = nullptr;
                llvm::Value* sb = load_slice_or_buf_value(sv, elem_ty, "SliceFindByte");
                if (sb == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Value* data_ptr = tag(builder_.CreateExtractValue(sb, {0}, "sfind.ptr"));
                llvm::Value* slen = tag(builder_.CreateExtractValue(sb, {1}, "sfind.len"));
                llvm::AllocaInst* res_slot = create_entry_alloca(cur_fn, i64_ty, "sfind.res");
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i64_ty, -1), res_slot));
                llvm::Value* nonempty = tag(builder_.CreateICmpSGT(
                    slen, llvm::ConstantInt::getSigned(i64_ty, 0), "sfind.nonempty"));
                llvm::BasicBlock* search_bb = llvm::BasicBlock::Create(ctx_, "sfind.search", cur_fn);
                llvm::BasicBlock* found_bb = llvm::BasicBlock::Create(ctx_, "sfind.found", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "sfind.done", cur_fn);
                tag(builder_.CreateCondBr(nonempty, search_bb, done_bb));

                builder_.SetInsertPoint(search_bb);
                llvm::Value* needle_i32 = tag(builder_.CreateZExt(nv.val, i32_ty, "sfind.needle"));
                llvm::Value* hit = tag(builder_.CreateCall(
                    get_or_declare_memchr(), {data_ptr, needle_i32, slen}, "sfind.hit"));
                llvm::Value* is_hit = tag(builder_.CreateICmpNE(
                    hit, llvm::ConstantPointerNull::get(ptr_ty), "sfind.ishit"));
                tag(builder_.CreateCondBr(is_hit, found_bb, done_bb));

                builder_.SetInsertPoint(found_bb);
                llvm::Value* hit_i = tag(builder_.CreatePtrToInt(hit, i64_ty, "sfind.hiti"));
                llvm::Value* base_i = tag(builder_.CreatePtrToInt(data_ptr, i64_ty, "sfind.basei"));
                llvm::Value* diff = tag(builder_.CreateSub(hit_i, base_i, "sfind.idx"));
                tag(builder_.CreateStore(diff, res_slot));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return TypedValue{tag(builder_.CreateLoad(i64_ty, res_slot, "slice_find_byte")),
                                  TelosType{TypeKind::I64}};
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                if (!node.vec || !node.additional) { set_error("Null operand in VecReserve"); return {}; }
                PlacePtr vp = lower_place_ptr(*node.vec, cur_fn, scopes, depth + 1);
                if (vp.ptr == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                while ((vp.pointee_type.kind == TypeKind::Own ||
                        vp.pointee_type.kind == TypeKind::Ref ||
                        vp.pointee_type.kind == TypeKind::MutRef ||
                        vp.pointee_type.kind == TypeKind::Box ||
                        vp.pointee_type.kind == TypeKind::Arc) &&
                       vp.pointee_type.elem) {
                    if (vp.pointee_type.kind == TypeKind::Arc) {
                        llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                        ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                        if (layout.ctrl_ty == nullptr) return {};
                        vp.ptr = tag(builder_.CreateStructGEP(layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                    } else if (vp.pointee_type.kind != TypeKind::Own) {
                        vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                    }
                    vp.pointee_type = *vp.pointee_type.elem;
                }
                if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                    set_error("VecReserve on non-Vec type");
                    return {};
                }
                const TelosType elem_ty = *vp.pointee_type.elem;
                TypedValue addv = lower_expr(*node.additional, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (addv.val == nullptr) return {};
                llvm::StructType* vty = lower_vec_type(elem_ty);
                llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                const TelosType res_ty = TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                llvm::StructType* rty = lower_result_type(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                if (vty == nullptr || elem_mem_ty == nullptr || rty == nullptr) return {};
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                const uint64_t elem_size = std::max<uint64_t>(
                    1u, llvm_mod_->getDataLayout().getTypeAllocSize(elem_mem_ty));

                llvm::AllocaInst* res_alloca = create_entry_alloca(cur_fn, rty, "vec_reserve.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));
                llvm::Value* data_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "vr.data.ptr"));
                llvm::Value* len_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 1, "vr.len.ptr"));
                llvm::Value* cap_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 2, "vr.cap.ptr"));
                llvm::Value* cur_len = tag(builder_.CreateLoad(i64_ty, len_fld, "vr.len"));
                llvm::Value* cur_cap = tag(builder_.CreateLoad(i64_ty, cap_fld, "vr.cap"));
                llvm::Value* avail = tag(builder_.CreateSub(cur_cap, cur_len, "vr.avail"));
                llvm::Value* enough = tag(builder_.CreateICmpSGE(avail, addv.val, "vr.enough"));

                llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "vr.ok", cur_fn);
                llvm::BasicBlock* grow_bb = llvm::BasicBlock::Create(ctx_, "vr.grow", cur_fn);
                llvm::BasicBlock* alloc_bb = llvm::BasicBlock::Create(ctx_, "vr.alloc", cur_fn);
                llvm::BasicBlock* oom_bb = llvm::BasicBlock::Create(ctx_, "vr.oom", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "vr.done", cur_fn);
                tag(builder_.CreateCondBr(enough, ok_bb, grow_bb));

                builder_.SetInsertPoint(grow_bb);
                llvm::Value* needed = tag(builder_.CreateAdd(cur_len, addv.val, "vr.needed"));
                llvm::Value* ovf = tag(builder_.CreateICmpSLT(needed, cur_len, "vr.ovf"));
                tag(builder_.CreateCondBr(ovf, oom_bb, alloc_bb));

                builder_.SetInsertPoint(alloc_bb);
                llvm::Value* doubled = tag(builder_.CreateMul(
                    cur_cap, llvm::ConstantInt::getSigned(i64_ty, 2), "vr.2x"));
                llvm::Value* min4 = tag(builder_.CreateSelect(
                    tag(builder_.CreateICmpSLT(doubled, llvm::ConstantInt::getSigned(i64_ty, 4))),
                    llvm::ConstantInt::getSigned(i64_ty, 4), doubled, "vr.min4"));
                llvm::Value* new_cap = tag(builder_.CreateSelect(
                    tag(builder_.CreateICmpSGT(needed, min4)), needed, min4, "vr.new_cap"));
                llvm::Value* new_bytes = tag(builder_.CreateMul(
                    new_cap, llvm::ConstantInt::get(i64_ty, elem_size), "vr.new_bytes"));
                llvm::Value* old_data = tag(builder_.CreateLoad(ptr_ty, data_fld, "vr.old_data"));
                llvm::Value* new_data = tag(builder_.CreateCall(
                    get_or_declare_realloc(), {old_data, new_bytes}, "vr.realloc"));
                llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                    new_data, llvm::ConstantPointerNull::get(ptr_ty), "vr.null"));
                llvm::BasicBlock* store_cap_bb = llvm::BasicBlock::Create(ctx_, "vr.store_cap", cur_fn);
                tag(builder_.CreateCondBr(is_null, oom_bb, store_cap_bb));

                builder_.SetInsertPoint(store_cap_bb);
                tag(builder_.CreateStore(new_data, data_fld));
                tag(builder_.CreateStore(new_cap, cap_fld));
                tag(builder_.CreateBr(ok_bb));

                builder_.SetInsertPoint(ok_bb);
                llvm::Value* final_cap = tag(builder_.CreateLoad(i64_ty, cap_fld, "vr.final_cap"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0),
                                         tag(builder_.CreateStructGEP(rty, res_alloca, 0))));
                tag(builder_.CreateStore(final_cap,
                                         tag(builder_.CreateStructGEP(rty, res_alloca, 1))));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(oom_bb);
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1),
                                         tag(builder_.CreateStructGEP(rty, res_alloca, 0))));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, -12),
                                         tag(builder_.CreateStructGEP(rty, res_alloca, 1))));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return TypedValue{tag(builder_.CreateLoad(rty, res_alloca, "vec_reserve")), res_ty};
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                if (!node.vec || !node.src) { set_error("Null operand in VecExtendSlice"); return {}; }
                PlacePtr vp = lower_place_ptr(*node.vec, cur_fn, scopes, depth + 1);
                if (vp.ptr == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                while ((vp.pointee_type.kind == TypeKind::Own ||
                        vp.pointee_type.kind == TypeKind::Ref ||
                        vp.pointee_type.kind == TypeKind::MutRef ||
                        vp.pointee_type.kind == TypeKind::Box ||
                        vp.pointee_type.kind == TypeKind::Arc) &&
                       vp.pointee_type.elem) {
                    if (vp.pointee_type.kind == TypeKind::Arc) {
                        llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                        ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                        if (layout.ctrl_ty == nullptr) return {};
                        vp.ptr = tag(builder_.CreateStructGEP(layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                    } else if (vp.pointee_type.kind != TypeKind::Own) {
                        vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                    }
                    vp.pointee_type = *vp.pointee_type.elem;
                }
                if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                    set_error("VecExtendSlice on non-Vec type");
                    return {};
                }
                const TelosType elem_ty = *vp.pointee_type.elem;
                TypedValue sv = lower_expr(*node.src, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (sv.val == nullptr) return {};
                const TelosType* src_elem_ty = nullptr;
                llvm::Value* sb = load_slice_or_buf_value(sv, src_elem_ty, "VecExtendSlice");
                if (sb == nullptr) return {};
                llvm::StructType* vty = lower_vec_type(elem_ty);
                llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                const TelosType res_ty = TelosType::make_result(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                llvm::StructType* rty = lower_result_type(TelosType{TypeKind::I64}, TelosType{TypeKind::I32});
                if (vty == nullptr || elem_mem_ty == nullptr || rty == nullptr) return {};
                llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                const uint64_t elem_size = std::max<uint64_t>(
                    1u, llvm_mod_->getDataLayout().getTypeAllocSize(elem_mem_ty));

                llvm::AllocaInst* res_alloca = create_entry_alloca(cur_fn, rty, "vec_ext.res");
                tag(builder_.CreateStore(llvm::ConstantAggregateZero::get(rty), res_alloca));
                llvm::Value* data_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "ve.data.ptr"));
                llvm::Value* len_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 1, "ve.len.ptr"));
                llvm::Value* cap_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 2, "ve.cap.ptr"));
                llvm::Value* cur_len = tag(builder_.CreateLoad(i64_ty, len_fld, "ve.len"));
                llvm::Value* cur_cap = tag(builder_.CreateLoad(i64_ty, cap_fld, "ve.cap"));
                llvm::Value* src_ptr = tag(builder_.CreateExtractValue(sb, {0}, "ve.src.ptr"));
                llvm::Value* src_len = tag(builder_.CreateExtractValue(sb, {1}, "ve.src.len"));

                llvm::Value* src_empty = tag(builder_.CreateICmpSLE(
                    src_len, llvm::ConstantInt::getSigned(i64_ty, 0), "ve.empty"));
                llvm::BasicBlock* nonempty_bb = llvm::BasicBlock::Create(ctx_, "ve.nonempty", cur_fn);
                llvm::BasicBlock* grow_bb = llvm::BasicBlock::Create(ctx_, "ve.grow", cur_fn);
                llvm::BasicBlock* copy_bb = llvm::BasicBlock::Create(ctx_, "ve.copy", cur_fn);
                llvm::BasicBlock* ok_bb = llvm::BasicBlock::Create(ctx_, "ve.ok", cur_fn);
                llvm::BasicBlock* oom_bb = llvm::BasicBlock::Create(ctx_, "ve.oom", cur_fn);
                llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "ve.done", cur_fn);
                tag(builder_.CreateCondBr(src_empty, ok_bb, nonempty_bb));

                builder_.SetInsertPoint(nonempty_bb);
                llvm::Value* needed = tag(builder_.CreateAdd(cur_len, src_len, "ve.needed"));
                llvm::Value* ovf = tag(builder_.CreateICmpSLT(needed, cur_len, "ve.ovf"));
                llvm::BasicBlock* chk_cap_bb = llvm::BasicBlock::Create(ctx_, "ve.chk_cap", cur_fn);
                tag(builder_.CreateCondBr(ovf, oom_bb, chk_cap_bb));

                builder_.SetInsertPoint(chk_cap_bb);
                llvm::Value* need_grow = tag(builder_.CreateICmpSGT(needed, cur_cap, "ve.need_grow"));
                tag(builder_.CreateCondBr(need_grow, grow_bb, copy_bb));

                builder_.SetInsertPoint(grow_bb);
                llvm::Value* doubled = tag(builder_.CreateMul(
                    cur_cap, llvm::ConstantInt::getSigned(i64_ty, 2), "ve.2x"));
                llvm::Value* min4 = tag(builder_.CreateSelect(
                    tag(builder_.CreateICmpSLT(doubled, llvm::ConstantInt::getSigned(i64_ty, 4))),
                    llvm::ConstantInt::getSigned(i64_ty, 4), doubled, "ve.min4"));
                llvm::Value* new_cap = tag(builder_.CreateSelect(
                    tag(builder_.CreateICmpSGT(needed, min4)), needed, min4, "ve.new_cap"));
                llvm::Value* new_bytes = tag(builder_.CreateMul(
                    new_cap, llvm::ConstantInt::get(i64_ty, elem_size), "ve.new_bytes"));
                llvm::Value* old_data = tag(builder_.CreateLoad(ptr_ty, data_fld, "ve.old_data"));
                llvm::Value* new_data = tag(builder_.CreateCall(
                    get_or_declare_realloc(), {old_data, new_bytes}, "ve.realloc"));
                llvm::Value* is_null = tag(builder_.CreateICmpEQ(
                    new_data, llvm::ConstantPointerNull::get(ptr_ty), "ve.null"));
                llvm::BasicBlock* grow_ok_bb = llvm::BasicBlock::Create(ctx_, "ve.grow_ok", cur_fn);
                tag(builder_.CreateCondBr(is_null, oom_bb, grow_ok_bb));

                builder_.SetInsertPoint(grow_ok_bb);
                tag(builder_.CreateStore(new_data, data_fld));
                tag(builder_.CreateStore(new_cap, cap_fld));
                tag(builder_.CreateBr(copy_bb));

                builder_.SetInsertPoint(copy_bb);
                llvm::Value* live_data = tag(builder_.CreateLoad(ptr_ty, data_fld, "ve.live_data"));
                llvm::Value* dst_slot = tag(builder_.CreateInBoundsGEP(
                    elem_mem_ty, live_data, cur_len, "ve.dst"));
                llvm::Value* copy_bytes = tag(builder_.CreateMul(
                    src_len, llvm::ConstantInt::get(i64_ty, elem_size), "ve.copy_bytes"));
                tag(builder_.CreateCall(get_or_declare_memmove(), {dst_slot, src_ptr, copy_bytes}));
                tag(builder_.CreateStore(needed, len_fld));
                tag(builder_.CreateBr(ok_bb));

                builder_.SetInsertPoint(ok_bb);
                llvm::Value* final_len = tag(builder_.CreateLoad(i64_ty, len_fld, "ve.final_len"));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 0),
                                         tag(builder_.CreateStructGEP(rty, res_alloca, 0))));
                tag(builder_.CreateStore(final_len,
                                         tag(builder_.CreateStructGEP(rty, res_alloca, 1))));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(oom_bb);
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, 1),
                                         tag(builder_.CreateStructGEP(rty, res_alloca, 0))));
                tag(builder_.CreateStore(llvm::ConstantInt::getSigned(i32_ty, -12),
                                         tag(builder_.CreateStructGEP(rty, res_alloca, 1))));
                tag(builder_.CreateBr(done_bb));

                builder_.SetInsertPoint(done_bb);
                return TypedValue{tag(builder_.CreateLoad(rty, res_alloca, "vec_extend_slice")), res_ty};
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe> || std::is_same_v<T, Expr::SliceLoadU16>) {
                constexpr bool is_u16 = std::is_same_v<T, Expr::SliceLoadU16>;
                if (!node.slice || !node.offset) { set_error("Null operand in slice load"); return {}; }
                TypedValue sv = lower_expr(*node.slice, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (sv.val == nullptr) return {};
                TypedValue ov = lower_expr(*node.offset, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (ov.val == nullptr) return {};
                const TelosType* elem_ty = nullptr;
                llvm::Value* sb_val = load_slice_or_buf_value(sv, elem_ty, "SliceLoad");
                if (sb_val == nullptr || elem_ty == nullptr || elem_ty->kind != TypeKind::U8) {
                    set_error("SliceLoad requires u8 element type");
                    return {};
                }
                llvm::Value* data_ptr = tag(builder_.CreateExtractValue(sb_val, {0}, "sload.data"));
                llvm::Value* ofs64 = ov.val;
                if (unwrap_own(ov.type).kind == TypeKind::I32) {
                    ofs64 = tag(builder_.CreateSExt(ov.val, llvm::Type::getInt64Ty(ctx_), "ofs.sext"));
                }
                llvm::Value* byte_ptr = tag(builder_.CreateInBoundsGEP(
                    llvm::Type::getInt8Ty(ctx_), data_ptr, ofs64, "sload.ptr"));
                const bool host_be = llvm_mod_->getDataLayout().isBigEndian();
                if constexpr (is_u16) {
                    llvm::Type* i16_ty = llvm::Type::getInt16Ty(ctx_);
                    llvm::Value* val = tag(builder_.CreateAlignedLoad(
                        i16_ty, byte_ptr, llvm::Align(1), "sload16.val"));
                    if (node.big_endian != host_be) {
                        llvm::Function* bswap = llvm::Intrinsic::getDeclaration(
                            llvm_mod_.get(), llvm::Intrinsic::bswap, {i16_ty});
                        val = tag(builder_.CreateCall(bswap, {val}, "sload16.bswap"));
                    }
                    llvm::Value* zval = tag(builder_.CreateZExt(
                        val, llvm::Type::getInt32Ty(ctx_), "sload16.u32"));
                    return TypedValue{zval, TelosType{TypeKind::U32}};
                } else {
                    llvm::Type* int_ty = (node.target_type.kind == TypeKind::U64)
                                             ? llvm::Type::getInt64Ty(ctx_)
                                             : llvm::Type::getInt32Ty(ctx_);
                    llvm::Value* val = tag(builder_.CreateAlignedLoad(
                        int_ty, byte_ptr, llvm::Align(1), "sload_be.val"));
                    if (!host_be) {
                        llvm::Function* bswap = llvm::Intrinsic::getDeclaration(
                            llvm_mod_.get(), llvm::Intrinsic::bswap, {int_ty});
                        val = tag(builder_.CreateCall(bswap, {val}, "sload_be.bswap"));
                    }
                    return TypedValue{val, node.target_type};
                }
            } else if constexpr (std::is_same_v<T, Expr::VarAddrMut>) {
                const VarSlot* slot = lookup_var(scopes, node.var_name);
                if (slot == nullptr || slot->alloca == nullptr) {
                    set_error("VarAddrMut on undeclared local variable: " + node.var_name);
                    return {};
                }
                return TypedValue{slot->alloca, TelosType::make_handle("RawBuf")};
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                if (!node.ptr || !node.byte_offset) {
                    set_error("Null operand in RawPtrOffset");
                    return {};
                }
                TypedValue pv = lower_expr(*node.ptr, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (pv.val == nullptr) return {};
                TypedValue ov = lower_expr(*node.byte_offset, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                if (ov.val == nullptr) return {};
                llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
                llvm::Value* gep = tag(builder_.CreateGEP(i8_ty, pv.val, {ov.val}, "rawptr.ofs"));
                return TypedValue{gep, TelosType::make_handle("RawBuf")};
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                if (!node.ptr) {
                    set_error("Null ptr in RawPtrLoadPtr");
                    return {};
                }
                TypedValue pv = lower_expr(*node.ptr, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (pv.val == nullptr) return {};
                llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                llvm::Value* loaded = tag(builder_.CreateAlignedLoad(ptr_ty, pv.val, llvm::Align(1), "rawptr.load_ptr"));
                return TypedValue{loaded, TelosType::make_handle("RawBuf")};
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                if (!node.ptr) {
                    set_error("Null ptr in RawPtrLoadScalar");
                    return {};
                }
                TypedValue pv = lower_expr(*node.ptr, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                if (pv.val == nullptr) return {};
                llvm::Type* int_ty = (node.value_type.kind == TypeKind::U64)
                                         ? llvm::Type::getInt64Ty(ctx_)
                                         : llvm::Type::getInt32Ty(ctx_);
                llvm::Value* loaded = tag(builder_.CreateAlignedLoad(int_ty, pv.val, llvm::Align(1), "rawptr.load_scalar"));
                return TypedValue{loaded, node.value_type};
            } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                llvm::Type* mem_ty = lower_mem_type(node.target_type);
                if (mem_ty == nullptr) {
                    set_error("Cannot compute sizeof_type for invalid type");
                    return {};
                }
                const uint64_t sz = llvm_mod_->getDataLayout().getTypeAllocSize(mem_ty);
                return TypedValue{
                    llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), sz),
                    TelosType{TypeKind::U64}};
            } else {
                set_error("Unsupported v0.4 expression in LLVM lowering");
                return {};
            }
        },
        expr.node);
}

bool ModuleLowerer::emit_abi_return(llvm::Value* rv, llvm::Function* cur_fn) {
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

bool ModuleLowerer::lower_stmt_list(const std::vector<Stmt>& stmts,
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
                    // Fast zero-copy path for `let x : stack_buf<T,N> = stack_buf_zero(T, N)`:
                    // zero-initialize the `[N x T]` entry alloca directly in place!
                    const bool is_stack_buf_zero_init =
                        node.init.has_value() &&
                        std::holds_alternative<Expr::StackBufZero>(node.init->node);
                    // Evaluate initializer BEFORE binding `node.name` into current scope.
                    llvm::Value* init_val = nullptr;
                    if (node.init.has_value() && !is_stack_buf_zero_init) {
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
                    uint64_t let_align = effective_type_align(node.type);
                    if (unwrapped_let_k == TypeKind::Atomic) {
                        const uint64_t sz = std::max<uint64_t>(
                            1u, llvm_mod_->getDataLayout().getTypeAllocSize(var_ty));
                        let_align = std::max<uint64_t>(let_align, sz);
                    } else if (unwrapped_let_k == TypeKind::Mutex ||
                               unwrapped_let_k == TypeKind::RwLock ||
                               unwrapped_let_k == TypeKind::CondVar) {
                        const uint64_t al = std::max<uint64_t>(
                            8u, llvm_mod_->getDataLayout().getABITypeAlign(var_ty).value());
                        let_align = std::max<uint64_t>(let_align, al);
                    }
                    if (let_align > 1) {
                        alloca->setAlignment(llvm::Align(let_align));
                    }
                    if (is_stack_buf_zero_init) {
                        const uint64_t total_bytes =
                            llvm_mod_->getDataLayout().getTypeAllocSize(var_ty);
                        if (total_bytes <= 64) {
                            tag(builder_.CreateStore(
                                llvm::ConstantAggregateZero::get(var_ty), alloca));
                        } else {
                            tag(builder_.CreateMemSet(
                                alloca,
                                builder_.getInt8(0),
                                llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), total_bytes),
                                alloca->getAlign()));
                        }
                    } else if (init_val != nullptr) {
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
                    if (std::holds_alternative<Expr::StackBufZero>(node.value.node)) {
                        const uint64_t total_bytes =
                            llvm_mod_->getDataLayout().getTypeAllocSize(slot->llvm_type);
                        if (total_bytes > 64) {
                            tag(builder_.CreateMemSet(
                                slot->alloca,
                                builder_.getInt8(0),
                                llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), total_bytes),
                                slot->alloca->getAlign()));
                        } else {
                            tag(builder_.CreateStore(
                                llvm::ConstantAggregateZero::get(slot->llvm_type), slot->alloca));
                        }
                    } else {
                        tag(builder_.CreateStore(
                            to_mem_value(val.val, slot->telos_type), slot->alloca));
                    }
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
                    if ((cur->kind != TypeKind::MutSlice && cur->kind != TypeKind::Buf &&
                         cur->kind != TypeKind::StackBuf) ||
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
                    llvm::Value* data_ptr = nullptr;
                    if (cur->kind == TypeKind::StackBuf) {
                        if (is_mut_ref) {
                            data_ptr = tag(builder_.CreateLoad(
                                llvm::PointerType::getUnqual(ctx_),
                                slot->alloca,
                                node.var_name + ".ptr"));
                        } else {
                            data_ptr = slot->alloca;
                        }
                    } else {
                        llvm::Value* slice_val = nullptr;
                        if (is_mut_ref) {
                            llvm::StructType* bty = lower_buf_type(elem_ty);
                            llvm::Value* buf_ptr = tag(builder_.CreateLoad(
                                llvm::PointerType::getUnqual(ctx_),
                                slot->alloca,
                                node.var_name + ".ptr"));
                            slice_val =
                                tag(builder_.CreateLoad(bty, buf_ptr, node.var_name + ".buf"));
                        } else {
                            slice_val = tag(builder_.CreateLoad(
                                slot->llvm_type, slot->alloca, node.var_name + ".load"));
                        }
                        data_ptr =
                            tag(builder_.CreateExtractValue(slice_val, {0}, "mut_slice.data"));
                    }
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
                } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                    const VarSlot* slot = lookup_var(scopes, node.var_name);
                    if (slot == nullptr) {
                        set_error("ArenaReset on undeclared variable: " + node.var_name);
                        return false;
                    }
                    const TelosType* cur = &slot->telos_type;
                    bool is_mut_ref = false;
                    while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::MutRef) && cur->elem) {
                        if (cur->kind == TypeKind::MutRef) is_mut_ref = true;
                        cur = cur->elem.get();
                    }
                    llvm::StructType* aty = lower_arena_type();
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::Value* arena_ptr =
                        is_mut_ref
                            ? tag(builder_.CreateLoad(ptr_ty, slot->alloca, node.var_name + ".ptr"))
                            : static_cast<llvm::Value*>(slot->alloca);
                    llvm::Value* off_ptr =
                        tag(builder_.CreateStructGEP(aty, arena_ptr, 2, "arena.reset.off"));
                    tag(builder_.CreateStore(llvm::ConstantInt::get(i64_ty, 0), off_ptr));
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    const size_t temp_mark = temp_drops_.size();
                    TypedValue ov =
                        lower_expr(node.offset, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (ov.val == nullptr) {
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
                        set_error("SliceStoreLe on undeclared variable during LLVM lowering: " +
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
                    if ((cur->kind != TypeKind::MutSlice && cur->kind != TypeKind::Buf &&
                         cur->kind != TypeKind::StackBuf) ||
                        !cur->elem || cur->elem->kind != TypeKind::U8) {
                        temp_drops_.resize(temp_mark);
                        set_error("SliceStoreLe requires mut_slice<u8>/buf<u8> variable: " +
                                  node.var_name);
                        return false;
                    }
                    llvm::Value* data_ptr = nullptr;
                    if (cur->kind == TypeKind::StackBuf) {
                        if (is_mut_ref) {
                            data_ptr = tag(builder_.CreateLoad(
                                llvm::PointerType::getUnqual(ctx_),
                                slot->alloca,
                                node.var_name + ".ptr"));
                        } else {
                            data_ptr = slot->alloca;
                        }
                    } else {
                        llvm::Value* slice_val = nullptr;
                        if (is_mut_ref) {
                            llvm::StructType* bty = lower_buf_type(*cur->elem);
                            llvm::Value* buf_ptr = tag(builder_.CreateLoad(
                                llvm::PointerType::getUnqual(ctx_),
                                slot->alloca,
                                node.var_name + ".ptr"));
                            slice_val =
                                tag(builder_.CreateLoad(bty, buf_ptr, node.var_name + ".buf"));
                        } else {
                            slice_val = tag(builder_.CreateLoad(
                                slot->llvm_type, slot->alloca, node.var_name + ".load"));
                        }
                        data_ptr =
                            tag(builder_.CreateExtractValue(slice_val, {0}, "slice_le.data"));
                    }
                    llvm::Value* ofs64 = ov.val;
                    if (unwrap_own(ov.type).kind == TypeKind::I32) {
                        ofs64 = tag(builder_.CreateSExt(
                            ov.val, llvm::Type::getInt64Ty(ctx_), "ofs.sext"));
                    }
                    llvm::Value* store_val = vv.val;
                    if (llvm_mod_->getDataLayout().isBigEndian()) {
                        llvm::Type* int_ty = (node.value_type.kind == TypeKind::U64)
                                                 ? llvm::Type::getInt64Ty(ctx_)
                                                 : llvm::Type::getInt32Ty(ctx_);
                        llvm::Function* bswap = llvm::Intrinsic::getDeclaration(
                            llvm_mod_.get(), llvm::Intrinsic::bswap, {int_ty});
                        store_val = tag(builder_.CreateCall(bswap, {store_val}, "slice_le.bswap"));
                    }
                    // Z3 proved 0 <= ofs64 <= len - width -> zero runtime bounds check!
                    llvm::Value* byte_ptr = tag(builder_.CreateInBoundsGEP(
                        llvm::Type::getInt8Ty(ctx_), data_ptr, ofs64, "slice_le.ptr"));
                    tag(builder_.CreateAlignedStore(store_val, byte_ptr, llvm::Align(1)));
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    const size_t temp_mark = temp_drops_.size();
                    TypedValue dstv =
                        lower_expr(node.dst, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (dstv.val == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    TypedValue dst_ofsv =
                        lower_expr(node.dst_ofs, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (dst_ofsv.val == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    TypedValue srcv =
                        lower_expr(node.src, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (srcv.val == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    TypedValue src_ofsv =
                        lower_expr(node.src_ofs, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (src_ofsv.val == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    TypedValue lenv =
                        lower_expr(node.len, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (lenv.val == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    const TelosType* dst_elem = nullptr;
                    llvm::Value* dst_sb = load_slice_or_buf_value(dstv, dst_elem, "SliceCopy.dst");
                    const TelosType* src_elem = nullptr;
                    llvm::Value* src_sb = load_slice_or_buf_value(srcv, src_elem, "SliceCopy.src");
                    if (dst_sb == nullptr || src_sb == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    if (dst_elem == nullptr || dst_elem->kind != TypeKind::U8 ||
                        src_elem == nullptr || src_elem->kind != TypeKind::U8) {
                        temp_drops_.resize(temp_mark);
                        set_error("SliceCopy requires u8 element type during LLVM lowering");
                        return false;
                    }
                    llvm::Value* dst_base =
                        tag(builder_.CreateExtractValue(dst_sb, {0}, "slice_copy.dst.base"));
                    llvm::Value* src_base =
                        tag(builder_.CreateExtractValue(src_sb, {0}, "slice_copy.src.base"));
                    llvm::Value* zero64 =
                        llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0);
                    llvm::Value* has_bytes =
                        tag(builder_.CreateICmpSGT(lenv.val, zero64, "slice_copy.nonempty"));

                    llvm::BasicBlock* copy_bb =
                        llvm::BasicBlock::Create(ctx_, "slice_copy.do", cur_fn);
                    llvm::BasicBlock* done_bb =
                        llvm::BasicBlock::Create(ctx_, "slice_copy.done", cur_fn);
                    tag(builder_.CreateCondBr(has_bytes, copy_bb, done_bb));

                    builder_.SetInsertPoint(copy_bb);
                    llvm::Type* i8_ty = llvm::Type::getInt8Ty(ctx_);
                    llvm::Value* dst_ptr = tag(builder_.CreateInBoundsGEP(
                        i8_ty, dst_base, dst_ofsv.val, "slice_copy.dst.ptr"));
                    llvm::Value* src_ptr = tag(builder_.CreateInBoundsGEP(
                        i8_ty, src_base, src_ofsv.val, "slice_copy.src.ptr"));
                    const bool src_is_mut = (unwrap_own(srcv.type).kind == TypeKind::MutSlice);
                    if (llvm::isa<llvm::ConstantInt>(lenv.val)) {
                        if (src_is_mut) {
                            tag(builder_.CreateMemMove(
                                dst_ptr, llvm::Align(1), src_ptr, llvm::Align(1), lenv.val));
                        } else {
                            tag(builder_.CreateMemCpy(
                                dst_ptr, llvm::Align(1), src_ptr, llvm::Align(1), lenv.val));
                        }
                        tag(builder_.CreateBr(done_bb));
                    } else {
                        // Load-all-then-store-all overlap-safe inline small copy for 1..32 bytes:
                        // eliminates glibc memcpy@PLT / memmove@PLT overhead on short keys, values,
                        // and B-tree array shifts while remaining 100% overlap-safe for mut_slice.
                        llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                        llvm::Type* i32_ty = llvm::Type::getInt32Ty(ctx_);
                        llvm::Type* i16_ty = llvm::Type::getInt16Ty(ctx_);
                        llvm::Type* v16i8_ty = llvm::FixedVectorType::get(i8_ty, 16);

                        auto emit_pair_copy = [&](llvm::Type* elem_ty, int64_t width) {
                            llvm::Value* tail_ofs = tag(builder_.CreateSub(
                                lenv.val, llvm::ConstantInt::get(i64_ty, width), "sc.tail_ofs"));
                            llvm::Value* s1 = tag(builder_.CreateInBoundsGEP(i8_ty, src_ptr, tail_ofs));
                            llvm::Value* d1 = tag(builder_.CreateInBoundsGEP(i8_ty, dst_ptr, tail_ofs));
                            // Load BOTH ends BEFORE storing either end -> strictly overlap-safe!
                            llvm::Value* v0 = tag(builder_.CreateAlignedLoad(elem_ty, src_ptr, llvm::Align(1)));
                            llvm::Value* v1 = tag(builder_.CreateAlignedLoad(elem_ty, s1, llvm::Align(1)));
                            tag(builder_.CreateAlignedStore(v0, dst_ptr, llvm::Align(1)));
                            tag(builder_.CreateAlignedStore(v1, d1, llvm::Align(1)));
                            tag(builder_.CreateBr(done_bb));
                        };

                        llvm::BasicBlock* small_le32_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.le32", cur_fn);
                        llvm::BasicBlock* large_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.large", cur_fn);
                        llvm::BasicBlock* copy17_32_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.17_32", cur_fn);
                        llvm::BasicBlock* le16_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.le16", cur_fn);
                        llvm::BasicBlock* copy8_16_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.8_16", cur_fn);
                        llvm::BasicBlock* lt8_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.lt8", cur_fn);
                        llvm::BasicBlock* copy4_7_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.4_7", cur_fn);
                        llvm::BasicBlock* lt4_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.lt4", cur_fn);
                        llvm::BasicBlock* copy2_3_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.2_3", cur_fn);
                        llvm::BasicBlock* copy1_bb =
                            llvm::BasicBlock::Create(ctx_, "slice_copy.1", cur_fn);

                        llvm::Value* is_le32 = tag(builder_.CreateICmpULE(
                            lenv.val, llvm::ConstantInt::get(i64_ty, 32)));
                        llvm::BranchInst* le32_br =
                            builder_.CreateCondBr(is_le32, small_le32_bb, large_bb);
                        tag(le32_br);
                        llvm::MDBuilder mdb(ctx_);
                        le32_br->setMetadata(
                            llvm::LLVMContext::MD_prof,
                            mdb.createBranchWeights(1000, 1));

                        builder_.SetInsertPoint(small_le32_bb);
                        llvm::Value* is_gt16 = tag(builder_.CreateICmpSGT(
                            lenv.val, llvm::ConstantInt::get(i64_ty, 16)));
                        tag(builder_.CreateCondBr(is_gt16, copy17_32_bb, le16_bb));

                        builder_.SetInsertPoint(copy17_32_bb);
                        emit_pair_copy(v16i8_ty, 16);

                        builder_.SetInsertPoint(le16_bb);
                        llvm::Value* is_ge8 = tag(builder_.CreateICmpSGE(
                            lenv.val, llvm::ConstantInt::get(i64_ty, 8)));
                        tag(builder_.CreateCondBr(is_ge8, copy8_16_bb, lt8_bb));

                        builder_.SetInsertPoint(copy8_16_bb);
                        emit_pair_copy(i64_ty, 8);

                        builder_.SetInsertPoint(lt8_bb);
                        llvm::Value* is_ge4 = tag(builder_.CreateICmpSGE(
                            lenv.val, llvm::ConstantInt::get(i64_ty, 4)));
                        tag(builder_.CreateCondBr(is_ge4, copy4_7_bb, lt4_bb));

                        builder_.SetInsertPoint(copy4_7_bb);
                        emit_pair_copy(i32_ty, 4);

                        builder_.SetInsertPoint(lt4_bb);
                        llvm::Value* is_ge2 = tag(builder_.CreateICmpSGE(
                            lenv.val, llvm::ConstantInt::get(i64_ty, 2)));
                        tag(builder_.CreateCondBr(is_ge2, copy2_3_bb, copy1_bb));

                        builder_.SetInsertPoint(copy2_3_bb);
                        emit_pair_copy(i16_ty, 2);

                        builder_.SetInsertPoint(copy1_bb);
                        llvm::Value* b0 = tag(builder_.CreateAlignedLoad(i8_ty, src_ptr, llvm::Align(1)));
                        tag(builder_.CreateAlignedStore(b0, dst_ptr, llvm::Align(1)));
                        tag(builder_.CreateBr(done_bb));

                        builder_.SetInsertPoint(large_bb);
                        if (src_is_mut) {
                            tag(builder_.CreateMemMove(
                                dst_ptr, llvm::Align(1), src_ptr, llvm::Align(1), lenv.val));
                        } else {
                            tag(builder_.CreateMemCpy(
                                dst_ptr, llvm::Align(1), src_ptr, llvm::Align(1), lenv.val));
                        }
                        tag(builder_.CreateBr(done_bb));
                    }

                    builder_.SetInsertPoint(done_bb);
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
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    constexpr bool is_write = std::is_same_v<T, Stmt::WithWriteLock>;
                    if (!require_x86_64_linux(is_write ? "WithWriteLock" : "WithReadLock")) {
                        return false;
                    }
                    const size_t temp_mark = temp_drops_.size();
                    SyncTarget tgt =
                        lower_rwlock_ptr(node.rwlock_expr, cur_fn, scopes, depth + 1);
                    if (tgt.ptr == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    llvm::StructType* rty = lower_rwlock_type(tgt.elem_type);
                    if (rty == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    tag(builder_.CreateCall(
                        get_or_declare_pthread_mutex_op(
                            is_write ? "pthread_rwlock_wrlock" : "pthread_rwlock_rdlock"),
                        {tgt.ptr}));

                    scopes.emplace_back();
                    const size_t lock_depth = scopes.size() - 1;
                    active_unlocks_.push_back(
                        ActiveUnlock{tgt.ptr, lock_depth, "pthread_rwlock_unlock"});

                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    llvm::Value* data_ptr =
                        tag(builder_.CreateStructGEP(rty, tgt.ptr, 1, "rwlock_data"));
                    llvm::AllocaInst* guard_alloca =
                        create_entry_alloca(cur_fn, ptr_ty, node.guard_name);
                    tag(builder_.CreateStore(data_ptr, guard_alloca));
                    scopes.back()[node.guard_name] = VarSlot{
                        guard_alloca,
                        ptr_ty,
                        is_write ? TelosType::make_mut_ref(tgt.elem_type)
                                 : TelosType::make_ref(tgt.elem_type),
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
                            get_or_declare_pthread_mutex_op("pthread_rwlock_unlock"),
                            {tgt.ptr}));
                        flush_temp_drops(temp_mark, cur_fn);
                    } else {
                        temp_drops_.resize(temp_mark);
                    }
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    if (!require_x86_64_linux("CondVarWait")) {
                        return false;
                    }
                    const size_t temp_mark = temp_drops_.size();
                    llvm::Value* cv_ptr =
                        lower_condvar_ptr(node.condvar, cur_fn, scopes, depth + 1);
                    if (cv_ptr == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    SyncTarget mtx = lower_mutex_ptr(node.mutex, cur_fn, scopes, depth + 1);
                    if (mtx.ptr == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    tag(builder_.CreateCall(
                        get_or_declare_pthread_cond_wait(), {cv_ptr, mtx.ptr}));
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    if (!require_x86_64_linux("CondVarNotify")) {
                        return false;
                    }
                    const size_t temp_mark = temp_drops_.size();
                    llvm::Value* cv_ptr =
                        lower_condvar_ptr(node.condvar, cur_fn, scopes, depth + 1);
                    if (cv_ptr == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    tag(builder_.CreateCall(
                        get_or_declare_pthread_mutex_op(
                            node.all ? "pthread_cond_broadcast" : "pthread_cond_signal"),
                        {cv_ptr}));
                    flush_temp_drops(temp_mark, cur_fn);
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
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    const size_t temp_mark = temp_drops_.size();
                    PlacePtr vp = lower_place_ptr(node.vec, cur_fn, scopes, depth + 1);
                    if (vp.ptr == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    while ((vp.pointee_type.kind == TypeKind::Own ||
                            vp.pointee_type.kind == TypeKind::Ref ||
                            vp.pointee_type.kind == TypeKind::MutRef ||
                            vp.pointee_type.kind == TypeKind::Box ||
                            vp.pointee_type.kind == TypeKind::Arc) &&
                           vp.pointee_type.elem) {
                        if (vp.pointee_type.kind == TypeKind::Arc) {
                            llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                            ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                            if (layout.ctrl_ty == nullptr) {
                                temp_drops_.resize(temp_mark);
                                return false;
                            }
                            vp.ptr = tag(builder_.CreateStructGEP(
                                layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                        } else if (vp.pointee_type.kind != TypeKind::Own) {
                            vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                        }
                        vp.pointee_type = *vp.pointee_type.elem;
                    }
                    if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                        set_error("VecSet on non-Vec type: " + type_to_string(vp.pointee_type));
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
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
                    const TelosType elem_ty = *vp.pointee_type.elem;
                    llvm::StructType* vty = lower_vec_type(elem_ty);
                    llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                    if (vty == nullptr || elem_mem_ty == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    llvm::Value* data_fld =
                        tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "vec.set.data.ptr"));
                    llvm::Value* data_ptr =
                        tag(builder_.CreateLoad(ptr_ty, data_fld, "vec.set.data"));
                    llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                        elem_mem_ty, data_ptr, iv.val, "vec.set.elem.ptr"));
                    if (type_needs_drop(elem_ty)) {
                        emit_drop_value(elem_ptr, elem_ty, cur_fn, 0);
                    }
                    tag(builder_.CreateStore(to_mem_value(vv.val, elem_ty), elem_ptr));
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    const size_t temp_mark = temp_drops_.size();
                    PlacePtr vp = lower_place_ptr(node.vec, cur_fn, scopes, depth + 1);
                    if (vp.ptr == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                    while ((vp.pointee_type.kind == TypeKind::Own ||
                            vp.pointee_type.kind == TypeKind::Ref ||
                            vp.pointee_type.kind == TypeKind::MutRef ||
                            vp.pointee_type.kind == TypeKind::Box ||
                            vp.pointee_type.kind == TypeKind::Arc) &&
                           vp.pointee_type.elem) {
                        if (vp.pointee_type.kind == TypeKind::Arc) {
                            llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.arc"));
                            ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                            if (layout.ctrl_ty == nullptr) {
                                temp_drops_.resize(temp_mark);
                                return false;
                            }
                            vp.ptr = tag(builder_.CreateStructGEP(
                                layout.ctrl_ty, c, layout.payload_idx, "vec.arc.pay"));
                        } else if (vp.pointee_type.kind != TypeKind::Own) {
                            vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vec.deref"));
                        }
                        vp.pointee_type = *vp.pointee_type.elem;
                    }
                    if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                        set_error("VecClear on non-Vec type: " + type_to_string(vp.pointee_type));
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    const TelosType elem_ty = *vp.pointee_type.elem;
                    llvm::StructType* vty = lower_vec_type(elem_ty);
                    llvm::Value* len_fld =
                        tag(builder_.CreateStructGEP(vty, vp.ptr, 1, "vec.clear.len.ptr"));
                    if (type_needs_drop(elem_ty)) {
                        llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                        if (elem_mem_ty != nullptr) {
                            llvm::Value* data_fld = tag(builder_.CreateStructGEP(
                                vty, vp.ptr, 0, "vec.clear.data.ptr"));
                            llvm::Value* data_ptr = tag(builder_.CreateLoad(
                                ptr_ty, data_fld, "vec.clear.data"));
                            llvm::Value* cur_len =
                                tag(builder_.CreateLoad(i64_ty, len_fld, "vec.clear.len"));
                            llvm::AllocaInst* idx_alloca =
                                create_entry_alloca(cur_fn, i64_ty, "vec.clear.idx");
                            tag(builder_.CreateStore(
                                llvm::ConstantInt::get(i64_ty, 0), idx_alloca));
                            llvm::BasicBlock* loop_cond =
                                llvm::BasicBlock::Create(ctx_, "vec.clear.cond", cur_fn);
                            llvm::BasicBlock* loop_body =
                                llvm::BasicBlock::Create(ctx_, "vec.clear.body", cur_fn);
                            llvm::BasicBlock* loop_end =
                                llvm::BasicBlock::Create(ctx_, "vec.clear.end", cur_fn);
                            tag(builder_.CreateBr(loop_cond));

                            builder_.SetInsertPoint(loop_cond);
                            llvm::Value* cur_i =
                                tag(builder_.CreateLoad(i64_ty, idx_alloca, "vec.clear.i"));
                            llvm::Value* cmp = tag(builder_.CreateICmpSLT(
                                cur_i, cur_len, "vec.clear.cmp"));
                            tag(builder_.CreateCondBr(cmp, loop_body, loop_end));

                            builder_.SetInsertPoint(loop_body);
                            llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                                elem_mem_ty, data_ptr, cur_i, "vec.clear.elem.ptr"));
                            emit_drop_value(elem_ptr, elem_ty, cur_fn, 0);
                            llvm::Value* next_i = tag(builder_.CreateAdd(
                                cur_i, llvm::ConstantInt::get(i64_ty, 1), "vec.clear.next"));
                            tag(builder_.CreateStore(next_i, idx_alloca));
                            tag(builder_.CreateBr(loop_cond));

                            builder_.SetInsertPoint(loop_end);
                        }
                    }
                    tag(builder_.CreateStore(llvm::ConstantInt::get(i64_ty, 0), len_fld));
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                    if (!require_x86_64_linux("OsErrnoSet")) return false;
                    const size_t temp_mark = temp_drops_.size();
                    TypedValue vv =
                        lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (vv.val == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    llvm::Value* eptr = tag(builder_.CreateCall(
                        get_or_declare_errno_location(), {}, "errno.set.ptr"));
                    tag(builder_.CreateStore(vv.val, eptr));
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                    if (!require_x86_64_linux("ThreadYield")) return false;
                    tag(builder_.CreateCall(get_or_declare_sched_yield(), {}));
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    const size_t temp_mark = temp_drops_.size();
                    TypedValue pv =
                        lower_expr(node.ptr, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (pv.val == nullptr) {
                        temp_drops_.resize(temp_mark);
                        return false;
                    }
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    llvm::Value* nonnull = tag(builder_.CreateICmpNE(
                        pv.val, llvm::ConstantPointerNull::get(ptr_ty), "afree.nonnull"));
                    llvm::BasicBlock* free_bb =
                        llvm::BasicBlock::Create(ctx_, "afree.do", cur_fn);
                    llvm::BasicBlock* done_bb =
                        llvm::BasicBlock::Create(ctx_, "afree.done", cur_fn);
                    tag(builder_.CreateCondBr(nonnull, free_bb, done_bb));
                    builder_.SetInsertPoint(free_bb);
                    tag(builder_.CreateCall(get_or_declare_free(), {pv.val}));
                    tag(builder_.CreateBr(done_bb));
                    builder_.SetInsertPoint(done_bb);
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    const size_t temp_mark = temp_drops_.size();
                    TypedValue dv = lower_expr(node.dst, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (dv.val == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    TypedValue vv = lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (vv.val == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    const TelosType* elem_ty = nullptr;
                    llvm::Value* sb = load_slice_or_buf_value(dv, elem_ty, "SliceFill");
                    if (sb == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::Value* ptr = tag(builder_.CreateExtractValue(sb, {0}, "sfill.ptr"));
                    llvm::Value* len = tag(builder_.CreateExtractValue(sb, {1}, "sfill.len"));
                    llvm::Value* nonempty = tag(builder_.CreateICmpSGT(
                        len, llvm::ConstantInt::getSigned(i64_ty, 0), "sfill.nonempty"));
                    llvm::BasicBlock* do_bb = llvm::BasicBlock::Create(ctx_, "sfill.do", cur_fn);
                    llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "sfill.done", cur_fn);
                    tag(builder_.CreateCondBr(nonempty, do_bb, done_bb));
                    builder_.SetInsertPoint(do_bb);
                    tag(builder_.CreateMemSet(ptr, vv.val, len, llvm::MaybeAlign(1)));
                    tag(builder_.CreateBr(done_bb));
                    builder_.SetInsertPoint(done_bb);
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    const size_t temp_mark = temp_drops_.size();
                    PlacePtr vp = lower_place_ptr(node.vec, cur_fn, scopes, depth + 1);
                    if (vp.ptr == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    while ((vp.pointee_type.kind == TypeKind::Own ||
                            vp.pointee_type.kind == TypeKind::Ref ||
                            vp.pointee_type.kind == TypeKind::MutRef ||
                            vp.pointee_type.kind == TypeKind::Box ||
                            vp.pointee_type.kind == TypeKind::Arc) &&
                           vp.pointee_type.elem) {
                        if (vp.pointee_type.kind == TypeKind::Arc) {
                            llvm::Value* c = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vt.arc"));
                            ArcCtrlLayout layout = lower_arc_ctrl_type(*vp.pointee_type.elem);
                            if (layout.ctrl_ty == nullptr) { temp_drops_.resize(temp_mark); return false; }
                            vp.ptr = tag(builder_.CreateStructGEP(layout.ctrl_ty, c, layout.payload_idx, "vt.arc.pay"));
                        } else if (vp.pointee_type.kind != TypeKind::Own) {
                            vp.ptr = tag(builder_.CreateLoad(ptr_ty, vp.ptr, "vt.deref"));
                        }
                        vp.pointee_type = *vp.pointee_type.elem;
                    }
                    if (vp.pointee_type.kind != TypeKind::Vec || !vp.pointee_type.elem) {
                        temp_drops_.resize(temp_mark);
                        set_error("VecTruncate on non-Vec type");
                        return false;
                    }
                    const TelosType elem_ty = *vp.pointee_type.elem;
                    TypedValue nv = lower_expr(node.new_len, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (nv.val == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    llvm::StructType* vty = lower_vec_type(elem_ty);
                    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::Value* data_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 0, "vt.data.ptr"));
                    llvm::Value* len_fld = tag(builder_.CreateStructGEP(vty, vp.ptr, 1, "vt.len.ptr"));
                    llvm::Value* old_len = tag(builder_.CreateLoad(i64_ty, len_fld, "vt.old_len"));
                    llvm::Value* shrink = tag(builder_.CreateICmpSLT(nv.val, old_len, "vt.shrink"));
                    llvm::BasicBlock* shrink_bb = llvm::BasicBlock::Create(ctx_, "vt.shrink", cur_fn);
                    llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "vt.done", cur_fn);
                    tag(builder_.CreateCondBr(shrink, shrink_bb, done_bb));

                    builder_.SetInsertPoint(shrink_bb);
                    if (type_needs_drop(elem_ty)) {
                        llvm::Type* elem_mem_ty = lower_mem_type(elem_ty);
                        if (elem_mem_ty != nullptr) {
                            llvm::Value* data_ptr = tag(builder_.CreateLoad(ptr_ty, data_fld, "vt.data"));
                            llvm::AllocaInst* idx_alloca = create_entry_alloca(cur_fn, i64_ty, "vt.idx");
                            tag(builder_.CreateStore(nv.val, idx_alloca));
                            llvm::BasicBlock* loop_cond = llvm::BasicBlock::Create(ctx_, "vt.cond", cur_fn);
                            llvm::BasicBlock* loop_body = llvm::BasicBlock::Create(ctx_, "vt.body", cur_fn);
                            llvm::BasicBlock* loop_end = llvm::BasicBlock::Create(ctx_, "vt.end", cur_fn);
                            tag(builder_.CreateBr(loop_cond));

                            builder_.SetInsertPoint(loop_cond);
                            llvm::Value* cur_i = tag(builder_.CreateLoad(i64_ty, idx_alloca, "vt.i"));
                            llvm::Value* cmp = tag(builder_.CreateICmpSLT(cur_i, old_len, "vt.cmp"));
                            tag(builder_.CreateCondBr(cmp, loop_body, loop_end));

                            builder_.SetInsertPoint(loop_body);
                            llvm::Value* elem_ptr = tag(builder_.CreateInBoundsGEP(
                                elem_mem_ty, data_ptr, cur_i, "vt.elem.ptr"));
                            emit_drop_value(elem_ptr, elem_ty, cur_fn, 0);
                            llvm::Value* next_i = tag(builder_.CreateAdd(
                                cur_i, llvm::ConstantInt::get(i64_ty, 1), "vt.next"));
                            tag(builder_.CreateStore(next_i, idx_alloca));
                            tag(builder_.CreateBr(loop_cond));

                            builder_.SetInsertPoint(loop_end);
                        }
                    }
                    tag(builder_.CreateStore(nv.val, len_fld));
                    tag(builder_.CreateBr(done_bb));

                    builder_.SetInsertPoint(done_bb);
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe> ||
                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                    constexpr bool is_u16 = std::is_same_v<T, Stmt::SliceStoreU16>;
                    const size_t temp_mark = temp_drops_.size();
                    TypedValue ov = lower_expr(node.offset, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (ov.val == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    TypedValue vv = lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (vv.val == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    const VarSlot* slot = lookup_var(scopes, node.var_name);
                    if (slot == nullptr) {
                        temp_drops_.resize(temp_mark);
                        set_error("SliceStore on undeclared variable: " + node.var_name);
                        return false;
                    }
                    const TelosType* cur = &slot->telos_type;
                    bool is_mut_ref = false;
                    while ((cur->kind == TypeKind::Own || cur->kind == TypeKind::MutRef) && cur->elem) {
                        if (cur->kind == TypeKind::MutRef) is_mut_ref = true;
                        cur = cur->elem.get();
                    }
                    if ((cur->kind != TypeKind::MutSlice && cur->kind != TypeKind::Buf &&
                         cur->kind != TypeKind::StackBuf) || !cur->elem || cur->elem->kind != TypeKind::U8) {
                        temp_drops_.resize(temp_mark);
                        set_error("SliceStore requires mut_slice<u8>/buf<u8>/stack_buf<u8,N>: " + node.var_name);
                        return false;
                    }
                    llvm::Value* data_ptr = nullptr;
                    if (cur->kind == TypeKind::StackBuf) {
                        data_ptr = is_mut_ref
                                       ? tag(builder_.CreateLoad(llvm::PointerType::getUnqual(ctx_),
                                                                 slot->alloca, node.var_name + ".ptr"))
                                       : static_cast<llvm::Value*>(slot->alloca);
                    } else {
                        llvm::Value* slice_val = nullptr;
                        if (is_mut_ref) {
                            llvm::StructType* bty = lower_buf_type(*cur->elem);
                            llvm::Value* buf_ptr = tag(builder_.CreateLoad(
                                llvm::PointerType::getUnqual(ctx_), slot->alloca, node.var_name + ".ptr"));
                            slice_val = tag(builder_.CreateLoad(bty, buf_ptr, node.var_name + ".buf"));
                        } else {
                            slice_val = tag(builder_.CreateLoad(slot->llvm_type, slot->alloca, node.var_name + ".load"));
                        }
                        data_ptr = tag(builder_.CreateExtractValue(slice_val, {0}, "sstore.data"));
                    }
                    llvm::Value* ofs64 = ov.val;
                    if (unwrap_own(ov.type).kind == TypeKind::I32) {
                        ofs64 = tag(builder_.CreateSExt(ov.val, llvm::Type::getInt64Ty(ctx_), "ofs.sext"));
                    }
                    llvm::Value* byte_ptr = tag(builder_.CreateInBoundsGEP(
                        llvm::Type::getInt8Ty(ctx_), data_ptr, ofs64, "sstore.ptr"));
                    const bool host_be = llvm_mod_->getDataLayout().isBigEndian();
                    if constexpr (is_u16) {
                        llvm::Type* i16_ty = llvm::Type::getInt16Ty(ctx_);
                        llvm::Value* v16 = tag(builder_.CreateTrunc(vv.val, i16_ty, "sstore16.trunc"));
                        if (node.big_endian != host_be) {
                            llvm::Function* bswap = llvm::Intrinsic::getDeclaration(
                                llvm_mod_.get(), llvm::Intrinsic::bswap, {i16_ty});
                            v16 = tag(builder_.CreateCall(bswap, {v16}, "sstore16.bswap"));
                        }
                        tag(builder_.CreateAlignedStore(v16, byte_ptr, llvm::Align(1)));
                    } else {
                        llvm::Value* store_val = vv.val;
                        if (!host_be) {
                            llvm::Function* bswap = llvm::Intrinsic::getDeclaration(
                                llvm_mod_.get(), llvm::Intrinsic::bswap, {store_val->getType()});
                            store_val = tag(builder_.CreateCall(bswap, {store_val}, "sstore_be.bswap"));
                        }
                        tag(builder_.CreateAlignedStore(store_val, byte_ptr, llvm::Align(1)));
                    }
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    if (!require_x86_64_linux("ThreadSleepNs")) return false;
                    const size_t temp_mark = temp_drops_.size();
                    TypedValue nsv = lower_expr(node.ns, cur_fn, scopes, depth + 1, /*allow_move=*/true);
                    if (nsv.val == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    llvm::Type* i64_ty = llvm::Type::getInt64Ty(ctx_);
                    llvm::PointerType* ptr_ty = llvm::PointerType::getUnqual(ctx_);
                    llvm::Value* pos = tag(builder_.CreateICmpSGT(
                        nsv.val, llvm::ConstantInt::getSigned(i64_ty, 0), "sleep.pos"));
                    llvm::BasicBlock* do_bb = llvm::BasicBlock::Create(ctx_, "sleep.do", cur_fn);
                    llvm::BasicBlock* done_bb = llvm::BasicBlock::Create(ctx_, "sleep.done", cur_fn);
                    tag(builder_.CreateCondBr(pos, do_bb, done_bb));

                    builder_.SetInsertPoint(do_bb);
                    llvm::StructType* ts_ty = llvm::StructType::get(ctx_, {i64_ty, i64_ty});
                    llvm::AllocaInst* ts_alloca = create_entry_alloca(cur_fn, ts_ty, "sleep.ts");
                    llvm::Value* billion = llvm::ConstantInt::getSigned(i64_ty, 1000000000LL);
                    llvm::Value* secs = tag(builder_.CreateSDiv(nsv.val, billion, "sleep.sec"));
                    llvm::Value* nsec = tag(builder_.CreateSRem(nsv.val, billion, "sleep.nsec"));
                    tag(builder_.CreateStore(secs, tag(builder_.CreateStructGEP(ts_ty, ts_alloca, 0))));
                    tag(builder_.CreateStore(nsec, tag(builder_.CreateStructGEP(ts_ty, ts_alloca, 1))));
                    tag(builder_.CreateCall(get_or_declare_nanosleep(),
                                            {ts_alloca, llvm::ConstantPointerNull::get(ptr_ty)}));
                    tag(builder_.CreateBr(done_bb));

                    builder_.SetInsertPoint(done_bb);
                    flush_temp_drops(temp_mark, cur_fn);
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                                     std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    const size_t temp_mark = temp_drops_.size();
                    TypedValue pv = lower_expr(node.ptr, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (pv.val == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    TypedValue vv = lower_expr(node.value, cur_fn, scopes, depth + 1, /*allow_move=*/false);
                    if (vv.val == nullptr) { temp_drops_.resize(temp_mark); return false; }
                    tag(builder_.CreateAlignedStore(vv.val, pv.val, llvm::Align(1)));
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

bool ModuleLowerer::is_pure_assume_expr(const Expr& expr,
                                        const ScopeStack& scopes,
                                        uint32_t depth) const noexcept {
    if (depth > kMaxIrDepth) {
        return false;
    }
    return std::visit(
        [&](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool> ||
                          std::is_same_v<T, Expr::LitI32> ||
                                 std::is_same_v<T, Expr::LitI64> ||
                                 std::is_same_v<T, Expr::LitU32> ||
                                 std::is_same_v<T, Expr::LitU64>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                const VarSlot* slot = lookup_var(scopes, node.name);
                return slot != nullptr && !is_float_kind(unwrap_own(slot->telos_type).kind);
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand != nullptr &&
                       is_pure_assume_expr(*node.operand, scopes, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (!node.lhs || !node.rhs) {
                    return false;
                }
                // Exclude potentially trapping / UB ops (Div, Rem, Shl, Shr) from assume lowering.
                switch (node.op) {
                    case BinaryOp::Div:
                    case BinaryOp::Rem:
                    case BinaryOp::Shl:
                    case BinaryOp::Shr:
                        return false;
                    default:
                        return is_pure_assume_expr(*node.lhs, scopes, depth + 1) &&
                               is_pure_assume_expr(*node.rhs, scopes, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice != nullptr &&
                       is_pure_assume_expr(*node.slice, scopes, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf != nullptr && is_pure_assume_expr(*node.buf, scopes, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap>) {
                return node.vec != nullptr && is_pure_assume_expr(*node.vec, scopes, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base != nullptr && is_pure_assume_expr(*node.base, scopes, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                // Allow pure integer/bool casts (skip float conversions that can poison).
                const TypeKind tk = unwrap_own(node.target_type).kind;
                if (is_float_kind(tk)) {
                    return false;
                }
                return node.operand != nullptr &&
                       is_pure_assume_expr(*node.operand, scopes, depth + 1);
            } else {
                return false;
            }
        },
        expr.node);
}

void ModuleLowerer::emit_requires_assumptions(const FuncDecl& fn_decl,
                                              llvm::Function* fn,
                                              const ScopeStack& scopes) {
    if (fn_decl.requires_exprs.empty()) {
        return;
    }
    const bool saved_overflow = cur_fn_overflow_proved_;
    cur_fn_overflow_proved_ = false;  // Never emit nsw poison inside speculative assume clauses.

    auto emit_clause = [&](auto& self, const Expr& clause, uint32_t depth) -> void {
        if (depth > kMaxIrDepth) {
            return;
        }
        if (const auto* bin = std::get_if<Expr::Binary>(&clause.node);
            bin != nullptr && bin->op == BinaryOp::And && bin->lhs && bin->rhs) {
            self(self, *bin->lhs, depth + 1);
            self(self, *bin->rhs, depth + 1);
            return;
        }
        if (!is_pure_assume_expr(clause, scopes, 0)) {
            return;
        }
        const size_t temp_mark = temp_drops_.size();
        TypedValue cv = lower_expr(clause, fn, scopes, 0, /*allow_move=*/false);
        flush_temp_drops(temp_mark, fn);
        if (cv.val != nullptr && cv.val->getType()->isIntegerTy(1)) {
            tag(builder_.CreateAssumption(cv.val));
        }
    };

    for (const auto& req : fn_decl.requires_exprs) {
        emit_clause(emit_clause, req, 0);
    }
    cur_fn_overflow_proved_ = saved_overflow;
}

bool ModuleLowerer::lower_function_bodies() {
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
            const uint64_t p_eff_align = effective_type_align(p.type);
            if (p_eff_align > 1) {
                alloca->setAlignment(llvm::Align(p_eff_align));
            }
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

        emit_requires_assumptions(fn_decl, fn, scopes);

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

llvm::Value* ModuleLowerer::lower_test_literal(const Expr& expr, TelosType expected_type) {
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

bool ModuleLowerer::emit_test_thunks() {
    if (thunks_.empty()) {
        return true;
    }

    std::unordered_map<std::string, const FuncDecl*> fn_by_id;
    fn_by_id.reserve(mod_ir_.functions.size());
    for (const auto& fn : mod_ir_.functions) {
        fn_by_id.emplace(fn.id, &fn);
    }

    for (const auto& thunk : thunks_) {
        const std::vector<ParamDecl>* target_params = nullptr;
        TelosType target_ret_type{TypeKind::Void};
        std::string target_label = thunk.target_fn_id;

        if (const auto decl_it = fn_by_id.find(thunk.target_fn_id); decl_it != fn_by_id.end()) {
            target_params = &decl_it->second->params;
            target_ret_type = decl_it->second->ret_type;
            target_label = decl_it->second->id;
        } else if (imports_ != nullptr) {
            if (const ImportedFuncView* imp_fn = imports_->find_func(thunk.target_fn_id);
                imp_fn != nullptr) {
                target_params = &imp_fn->params;
                target_ret_type = imp_fn->ret_type;
            }
        }

        const auto llvm_it = callee_map_.find(thunk.target_fn_id);
        if (target_params == nullptr || llvm_it == callee_map_.end()) {
            set_error("Unknown target function '" + thunk.target_fn_id +
                      "' for JIT test thunk '" + thunk.thunk_name + "'");
            return false;
        }
        llvm::Function* target_fn = llvm_it->second;
        if (thunk.args.size() != target_params->size()) {
            set_error("Argument count mismatch in JIT test thunk '" + thunk.thunk_name + "'");
            return false;
        }

        llvm::Type* thunk_ret_ty = nullptr;
        switch (target_ret_type.kind) {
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
                          std::string(type_to_string(target_ret_type)) +
                          "' in JIT test thunk for '" + target_label + "'");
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
            llvm::Value* v = lower_test_literal(thunk.args[j], (*target_params)[j].type);
            if (v == nullptr) {
                return false;
            }
            arg_vals.push_back(v);
        }

        if (target_ret_type.kind == TypeKind::Void) {
            llvm::CallInst* call_val = builder_.CreateCall(target_fn, arg_vals);
            for (unsigned j = 0; j < target_params->size(); ++j) {
                if (needs_zext_abi(unwrap_own((*target_params)[j].type).kind)) {
                    call_val->addParamAttr(j, llvm::Attribute::ZExt);
                }
            }
            builder_.CreateRet(llvm::ConstantInt::get(llvm::Type::getInt64Ty(ctx_), 0));
        } else {
            llvm::CallInst* call_val = builder_.CreateCall(target_fn, arg_vals, "res");
            for (unsigned j = 0; j < target_params->size(); ++j) {
                if (needs_zext_abi(unwrap_own((*target_params)[j].type).kind)) {
                    call_val->addParamAttr(j, llvm::Attribute::ZExt);
                }
            }
            if (needs_zext_abi(unwrap_own(target_ret_type).kind)) {
                call_val->addRetAttr(llvm::Attribute::ZExt);
            }
            switch (target_ret_type.kind) {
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

}  // namespace telos::codegen_detail
