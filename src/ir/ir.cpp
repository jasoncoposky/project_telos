#include "telos/ir.hpp"

#include <type_traits>
#include <utility>

namespace telos {

namespace {

bool type_ptr_equal(const std::unique_ptr<TelosType>& a, const std::unique_ptr<TelosType>& b) {
    if (a == nullptr && b == nullptr) {
        return true;
    }
    if (a == nullptr || b == nullptr) {
        return false;
    }
    return *a == *b;
}

bool expr_ptr_equal(const std::unique_ptr<Expr>& a, const std::unique_ptr<Expr>& b) {
    if (a == nullptr && b == nullptr) {
        return true;
    }
    if (a == nullptr || b == nullptr) {
        return false;
    }
    return *a == *b;
}

Expr::Variant clone_expr_variant(const Expr::Variant& v) {
    return std::visit(
        [](const auto& node) -> Expr::Variant {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Unary>) {
                Expr::Unary copy;
                copy.op = node.op;
                if (node.operand) {
                    copy.operand = std::make_unique<Expr>(node.operand->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                Expr::Binary copy;
                copy.op = node.op;
                if (node.lhs) {
                    copy.lhs = std::make_unique<Expr>(node.lhs->clone());
                }
                if (node.rhs) {
                    copy.rhs = std::make_unique<Expr>(node.rhs->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                Expr::Call copy;
                copy.callee_id = node.callee_id;
                copy.args.reserve(node.args.size());
                for (const auto& arg : node.args) {
                    copy.args.push_back(arg.clone());
                }
                copy.type_args = node.type_args;
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                Expr::StructInit copy;
                copy.type_name = node.type_name;
                copy.field_values.reserve(node.field_values.size());
                for (const auto& fv : node.field_values) {
                    copy.field_values.push_back(fv.clone());
                }
                copy.type_args = node.type_args;
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                Expr::FieldGet copy;
                copy.field_name = node.field_name;
                if (node.base) {
                    copy.base = std::make_unique<Expr>(node.base->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                Expr::EnumInit copy;
                copy.enum_name = node.enum_name;
                copy.variant_name = node.variant_name;
                if (node.payload) {
                    copy.payload = std::make_unique<Expr>(node.payload->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::OkExpr>) {
                Expr::OkExpr copy;
                copy.ok_type = node.ok_type;
                copy.err_type = node.err_type;
                if (node.value) {
                    copy.value = std::make_unique<Expr>(node.value->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ErrExpr>) {
                Expr::ErrExpr copy;
                copy.ok_type = node.ok_type;
                copy.err_type = node.err_type;
                if (node.value) {
                    copy.value = std::make_unique<Expr>(node.value->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                Expr::SliceLen copy;
                if (node.slice) {
                    copy.slice = std::make_unique<Expr>(node.slice->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                Expr::SliceIndex copy;
                if (node.slice) {
                    copy.slice = std::make_unique<Expr>(node.slice->clone());
                }
                if (node.index) {
                    copy.index = std::make_unique<Expr>(node.index->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                Expr::SliceLoadLe copy;
                copy.target_type = node.target_type;
                if (node.slice) {
                    copy.slice = std::make_unique<Expr>(node.slice->clone());
                }
                if (node.offset) {
                    copy.offset = std::make_unique<Expr>(node.offset->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                Expr::SubSlice copy;
                if (node.slice) {
                    copy.slice = std::make_unique<Expr>(node.slice->clone());
                }
                if (node.start) {
                    copy.start = std::make_unique<Expr>(node.start->clone());
                }
                if (node.len) {
                    copy.len = std::make_unique<Expr>(node.len->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                Expr::Deref copy;
                if (node.operand) {
                    copy.operand = std::make_unique<Expr>(node.operand->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                Expr::Cast copy;
                copy.target_type = node.target_type;
                if (node.operand) {
                    copy.operand = std::make_unique<Expr>(node.operand->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                Expr::BitCast copy;
                copy.target_type = node.target_type;
                if (node.operand) {
                    copy.operand = std::make_unique<Expr>(node.operand->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                Expr::BoxNew copy;
                copy.elem_type = node.elem_type;
                if (node.value) {
                    copy.value = std::make_unique<Expr>(node.value->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                Expr::BufAlloc copy;
                copy.elem_type = node.elem_type;
                if (node.len) {
                    copy.len = std::make_unique<Expr>(node.len->clone());
                }
                copy.align_bytes = node.align_bytes;
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                return node;
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                Expr::ArenaCreate copy;
                if (node.cap) {
                    copy.cap = std::make_unique<Expr>(node.cap->clone());
                }
                copy.align_bytes = node.align_bytes;
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                Expr::ArenaAlloc copy;
                copy.var_name = node.var_name;
                copy.elem_type = node.elem_type;
                if (node.len) {
                    copy.len = std::make_unique<Expr>(node.len->clone());
                }
                copy.align_bytes = node.align_bytes;
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed>) {
                Expr::ArenaUsed copy;
                if (node.arena) {
                    copy.arena = std::make_unique<Expr>(node.arena->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArenaCap>) {
                Expr::ArenaCap copy;
                if (node.arena) {
                    copy.arena = std::make_unique<Expr>(node.arena->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                Expr::BufLen copy;
                if (node.buf) {
                    copy.buf = std::make_unique<Expr>(node.buf->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::MutexNew>) {
                Expr::MutexNew copy;
                copy.elem_type = node.elem_type;
                if (node.init) {
                    copy.init = std::make_unique<Expr>(node.init->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::AtomicNew>) {
                Expr::AtomicNew copy;
                copy.elem_type = node.elem_type;
                if (node.init) {
                    copy.init = std::make_unique<Expr>(node.init->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                Expr::AtomicLoad copy;
                if (node.target) {
                    copy.target = std::make_unique<Expr>(node.target->clone());
                }
                copy.order = node.order;
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                Expr::AtomicFetchAdd copy;
                if (node.target) {
                    copy.target = std::make_unique<Expr>(node.target->clone());
                }
                if (node.delta) {
                    copy.delta = std::make_unique<Expr>(node.delta->clone());
                }
                copy.order = node.order;
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                Expr::AtomicCas copy;
                if (node.target) {
                    copy.target = std::make_unique<Expr>(node.target->clone());
                }
                if (node.expected) {
                    copy.expected = std::make_unique<Expr>(node.expected->clone());
                }
                if (node.desired) {
                    copy.desired = std::make_unique<Expr>(node.desired->clone());
                }
                copy.success_order = node.success_order;
                copy.failure_order = node.failure_order;
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                Expr::Spawn copy;
                copy.callee_id = node.callee_id;
                copy.args.reserve(node.args.size());
                for (const auto& arg : node.args) {
                    copy.args.push_back(arg.clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::FnPtrIsNull>) {
                Expr::FnPtrIsNull copy;
                if (node.operand) {
                    copy.operand = std::make_unique<Expr>(node.operand->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                Expr::CallIndirect copy;
                if (node.callee) {
                    copy.callee = std::make_unique<Expr>(node.callee->clone());
                }
                copy.args.reserve(node.args.size());
                for (const auto& arg : node.args) {
                    copy.args.push_back(arg.clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                Expr::CondVarWaitTimeout copy;
                if (node.condvar) {
                    copy.condvar = std::make_unique<Expr>(node.condvar->clone());
                }
                if (node.mutex) {
                    copy.mutex = std::make_unique<Expr>(node.mutex->clone());
                }
                if (node.timeout_ns) {
                    copy.timeout_ns = std::make_unique<Expr>(node.timeout_ns->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::RwLockNew>) {
                Expr::RwLockNew copy;
                copy.elem_type = node.elem_type;
                if (node.init) {
                    copy.init = std::make_unique<Expr>(node.init->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcNew>) {
                Expr::ArcNew copy;
                copy.elem_type = node.elem_type;
                if (node.value) {
                    copy.value = std::make_unique<Expr>(node.value->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcClone>) {
                Expr::ArcClone copy;
                if (node.arc) {
                    copy.arc = std::make_unique<Expr>(node.arc->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                Expr::ArcDeref copy;
                if (node.arc) {
                    copy.arc = std::make_unique<Expr>(node.arc->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                Expr::ArcStrongCount copy;
                if (node.arc) {
                    copy.arc = std::make_unique<Expr>(node.arc->clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                Expr::VecLen copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecCap>) {
                Expr::VecCap copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                Expr::VecPush copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                if (node.value) copy.value = std::make_unique<Expr>(node.value->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecPop>) {
                Expr::VecPop copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecGet>) {
                Expr::VecGet copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                if (node.index) copy.index = std::make_unique<Expr>(node.index->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecBorrow>) {
                Expr::VecBorrow copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                if (node.index) copy.index = std::make_unique<Expr>(node.index->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecBorrowMut>) {
                Expr::VecBorrowMut copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                if (node.index) copy.index = std::make_unique<Expr>(node.index->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecRemove>) {
                Expr::VecRemove copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                if (node.index) copy.index = std::make_unique<Expr>(node.index->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecAsSlice>) {
                Expr::VecAsSlice copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecAsMutSlice>) {
                Expr::VecAsMutSlice copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                Expr::ArcNewWithDrop copy;
                copy.elem_type = node.elem_type;
                if (node.value) copy.value = std::make_unique<Expr>(node.value->clone());
                if (node.drop_fn) copy.drop_fn = std::make_unique<Expr>(node.drop_fn->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcIntoRaw>) {
                Expr::ArcIntoRaw copy;
                copy.tag = node.tag;
                if (node.arc) copy.arc = std::make_unique<Expr>(node.arc->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw>) {
                Expr::ArcFromRaw copy;
                copy.elem_type = node.elem_type;
                if (node.raw) copy.raw = std::make_unique<Expr>(node.raw->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcBorrowRaw>) {
                Expr::ArcBorrowRaw copy;
                copy.elem_type = node.elem_type;
                if (node.raw) copy.raw = std::make_unique<Expr>(node.raw->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::ArcCloneRaw>) {
                Expr::ArcCloneRaw copy;
                copy.elem_type = node.elem_type;
                if (node.raw) copy.raw = std::make_unique<Expr>(node.raw->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchSub>) {
                Expr::AtomicFetchSub copy;
                copy.order = node.order;
                if (node.target) copy.target = std::make_unique<Expr>(node.target->clone());
                if (node.delta) copy.delta = std::make_unique<Expr>(node.delta->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                Expr::AtomicSwap copy;
                copy.order = node.order;
                if (node.target) copy.target = std::make_unique<Expr>(node.target->clone());
                if (node.value) copy.value = std::make_unique<Expr>(node.value->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull>) {
                Expr::HandleIsNull copy;
                if (node.operand) copy.operand = std::make_unique<Expr>(node.operand->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice>) {
                Expr::RawPtrAsSlice copy;
                if (node.ptr) copy.ptr = std::make_unique<Expr>(node.ptr->clone());
                if (node.len) copy.len = std::make_unique<Expr>(node.len->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                Expr::RawPtrAsMutSlice copy;
                if (node.ptr) copy.ptr = std::make_unique<Expr>(node.ptr->clone());
                if (node.len) copy.len = std::make_unique<Expr>(node.len->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceAsRawPtr>) {
                Expr::SliceAsRawPtr copy;
                if (node.slice) copy.slice = std::make_unique<Expr>(node.slice->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                Expr::AlignedAllocBytes copy;
                if (node.align) copy.align = std::make_unique<Expr>(node.align->clone());
                if (node.size) copy.size = std::make_unique<Expr>(node.size->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::StrzAsSlice>) {
                Expr::StrzAsSlice copy;
                if (node.operand) copy.operand = std::make_unique<Expr>(node.operand->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                Expr::SliceCmp copy;
                if (node.a) copy.a = std::make_unique<Expr>(node.a->clone());
                if (node.b) copy.b = std::make_unique<Expr>(node.b->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                Expr::SliceEq copy;
                if (node.a) copy.a = std::make_unique<Expr>(node.a->clone());
                if (node.b) copy.b = std::make_unique<Expr>(node.b->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                Expr::SliceFindByte copy;
                if (node.slice) copy.slice = std::make_unique<Expr>(node.slice->clone());
                if (node.needle) copy.needle = std::make_unique<Expr>(node.needle->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                Expr::VecReserve copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                if (node.additional) copy.additional = std::make_unique<Expr>(node.additional->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                Expr::VecExtendSlice copy;
                if (node.vec) copy.vec = std::make_unique<Expr>(node.vec->clone());
                if (node.src) copy.src = std::make_unique<Expr>(node.src->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadBe>) {
                Expr::SliceLoadBe copy;
                copy.target_type = node.target_type;
                if (node.slice) copy.slice = std::make_unique<Expr>(node.slice->clone());
                if (node.offset) copy.offset = std::make_unique<Expr>(node.offset->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadU16>) {
                Expr::SliceLoadU16 copy;
                copy.big_endian = node.big_endian;
                if (node.slice) copy.slice = std::make_unique<Expr>(node.slice->clone());
                if (node.offset) copy.offset = std::make_unique<Expr>(node.offset->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::RawPtrOffset>) {
                Expr::RawPtrOffset copy;
                if (node.ptr) copy.ptr = std::make_unique<Expr>(node.ptr->clone());
                if (node.byte_offset) copy.byte_offset = std::make_unique<Expr>(node.byte_offset->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadPtr>) {
                Expr::RawPtrLoadPtr copy;
                if (node.ptr) copy.ptr = std::make_unique<Expr>(node.ptr->clone());
                return copy;
            } else if constexpr (std::is_same_v<T, Expr::RawPtrLoadScalar>) {
                Expr::RawPtrLoadScalar copy;
                copy.value_type = node.value_type;
                if (node.ptr) copy.ptr = std::make_unique<Expr>(node.ptr->clone());
                return copy;
            } else {
                return node;
            }
        },
        v);
}

Stmt::Variant clone_stmt_variant(const Stmt::Variant& v) {
    return std::visit(
        [](const auto& node) -> Stmt::Variant {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Stmt::Let>) {
                Stmt::Let copy;
                copy.name = node.name;
                copy.type = node.type;
                if (node.init.has_value()) {
                    copy.init = node.init->clone();
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                return Stmt::Assign{node.name, node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::If>) {
                Stmt::If copy;
                copy.cond = node.cond.clone();
                copy.then_body.reserve(node.then_body.size());
                for (const auto& s : node.then_body) {
                    copy.then_body.push_back(s.clone());
                }
                copy.else_body.reserve(node.else_body.size());
                for (const auto& s : node.else_body) {
                    copy.else_body.push_back(s.clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Stmt::While>) {
                Stmt::While copy;
                copy.cond = node.cond.clone();
                copy.invariants.reserve(node.invariants.size());
                for (const auto& inv : node.invariants) {
                    copy.invariants.push_back(inv.clone());
                }
                if (node.decreases.has_value()) {
                    copy.decreases = node.decreases->clone();
                }
                copy.body.reserve(node.body.size());
                for (const auto& s : node.body) {
                    copy.body.push_back(s.clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                Stmt::Return copy;
                if (node.value.has_value()) {
                    copy.value = node.value->clone();
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                return Stmt::ExprStmt{node.expr.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                return Stmt::FieldSet{node.var_name, node.field_name, node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                return Stmt::DerefAssign{node.var_name, node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                Stmt::Match copy;
                copy.scrutinee = node.scrutinee.clone();
                copy.arms.reserve(node.arms.size());
                for (const auto& arm : node.arms) {
                    copy.arms.push_back(arm);
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                return Stmt::SliceSet{node.var_name, node.index.clone(), node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                return Stmt::SliceCopy{
                    node.dst.clone(),
                    node.dst_ofs.clone(),
                    node.src.clone(),
                    node.src_ofs.clone(),
                    node.len.clone(),
                };
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                return Stmt::SliceStoreLe{
                    node.value_type,
                    node.var_name,
                    node.offset.clone(),
                    node.value.clone(),
                };
            } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                return Stmt::AtomicStore{node.target.clone(), node.value.clone(), node.order};
            } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                return node;
            } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                return Stmt::CondVarWait{node.condvar.clone(), node.mutex.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                return Stmt::CondVarNotify{node.condvar.clone(), node.all};
            } else if constexpr (std::is_same_v<T, Stmt::WithReadLock>) {
                Stmt::WithReadLock copy;
                copy.rwlock_expr = node.rwlock_expr.clone();
                copy.guard_name = node.guard_name;
                copy.body.reserve(node.body.size());
                for (const auto& s : node.body) {
                    copy.body.push_back(s.clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Stmt::WithWriteLock>) {
                Stmt::WithWriteLock copy;
                copy.rwlock_expr = node.rwlock_expr.clone();
                copy.guard_name = node.guard_name;
                copy.body.reserve(node.body.size());
                for (const auto& s : node.body) {
                    copy.body.push_back(s.clone());
                }
                return copy;
            } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                return Stmt::VecSet{node.vec.clone(), node.index.clone(), node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                return Stmt::VecClear{node.vec.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::OsErrnoSet>) {
                return Stmt::OsErrnoSet{node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::ThreadYield>) {
                return node;
            } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                return Stmt::AlignedFreeBytes{node.ptr.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                return Stmt::SliceFill{node.dst.clone(), node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                return Stmt::VecTruncate{node.vec.clone(), node.new_len.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreBe>) {
                return Stmt::SliceStoreBe{
                    node.value_type, node.var_name, node.offset.clone(), node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::SliceStoreU16>) {
                return Stmt::SliceStoreU16{
                    node.big_endian, node.var_name, node.offset.clone(), node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                return Stmt::ThreadSleepNs{node.ns.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr>) {
                return Stmt::RawPtrStorePtr{node.ptr.clone(), node.value.clone()};
            } else if constexpr (std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                return Stmt::RawPtrStoreScalar{node.value_type, node.ptr.clone(), node.value.clone()};
            } else {
                // Stmt::WithLock
                Stmt::WithLock copy;
                copy.mutex_expr = node.mutex_expr.clone();
                copy.guard_name = node.guard_name;
                copy.body.reserve(node.body.size());
                for (const auto& s : node.body) {
                    copy.body.push_back(s.clone());
                }
                return copy;
            }
        },
        v);
}

bool is_v3_type(const TelosType& t) noexcept {
    switch (t.kind) {
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::StrZ:
        case TypeKind::U32:
        case TypeKind::U64:
        case TypeKind::F32:
        case TypeKind::F64:
            return false;
        case TypeKind::Struct:
        case TypeKind::Enum:
        case TypeKind::Result:
        case TypeKind::Slice:
        case TypeKind::Own:
        case TypeKind::Ref:
        case TypeKind::MutRef:
        case TypeKind::Handle:
            return true;
        case TypeKind::MutSlice:
        case TypeKind::Box:
        case TypeKind::Buf:
        case TypeKind::Mutex:
        case TypeKind::Atomic:
        case TypeKind::ThreadHandle:
        case TypeKind::TypeParam:
        case TypeKind::TypeApp:
        case TypeKind::StackBuf:
        case TypeKind::Arena:
        case TypeKind::FnPtr:
        case TypeKind::CondVar:
        case TypeKind::RwLock:
        case TypeKind::Arc:
        case TypeKind::Vec:
            return false;
    }
    return false;
}

bool is_v4_type(const TelosType& t, uint32_t depth = 0) noexcept {
    if (depth > kMaxTypeDepth) {
        return false;
    }
    switch (t.kind) {
        case TypeKind::U32:
        case TypeKind::U64:
        case TypeKind::F32:
        case TypeKind::F64:
        case TypeKind::MutSlice:
        case TypeKind::Box:
        case TypeKind::Buf:
        case TypeKind::Mutex:
        case TypeKind::Atomic:
        case TypeKind::ThreadHandle:
            return true;
        case TypeKind::Result:
            return (t.elem && is_v4_type(*t.elem, depth + 1)) ||
                   (t.err_type && is_v4_type(*t.err_type, depth + 1));
        case TypeKind::Slice:
        case TypeKind::Own:
        case TypeKind::Ref:
        case TypeKind::MutRef:
            return t.elem && is_v4_type(*t.elem, depth + 1);
        case TypeKind::TypeApp:
            for (const auto& arg : t.type_args) {
                if (is_v4_type(arg, depth + 1)) return true;
            }
            return false;
        case TypeKind::Void:
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::StrZ:
        case TypeKind::Struct:
        case TypeKind::Enum:
        case TypeKind::Handle:
        case TypeKind::TypeParam:
        case TypeKind::StackBuf:
        case TypeKind::Arena:
        case TypeKind::FnPtr:
        case TypeKind::CondVar:
        case TypeKind::RwLock:
        case TypeKind::Arc:
        case TypeKind::Vec:
            return false;
    }
    return false;
}

bool expr_uses_v4(const Expr& expr) noexcept {
    return std::visit(
        [](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitU32> ||
                          std::is_same_v<T, Expr::LitU64> ||
                          std::is_same_v<T, Expr::LitF32> ||
                          std::is_same_v<T, Expr::LitF64> ||
                          std::is_same_v<T, Expr::Cast> ||
                          std::is_same_v<T, Expr::BitCast> ||
                          std::is_same_v<T, Expr::SubSlice> ||
                          std::is_same_v<T, Expr::BoxNew> ||
                          std::is_same_v<T, Expr::BufAlloc> ||
                          std::is_same_v<T, Expr::BufLen> ||
                          std::is_same_v<T, Expr::BufAsSlice> ||
                          std::is_same_v<T, Expr::BufAsMutSlice> ||
                          std::is_same_v<T, Expr::MutexNew> ||
                          std::is_same_v<T, Expr::AtomicNew> ||
                          std::is_same_v<T, Expr::AtomicLoad> ||
                          std::is_same_v<T, Expr::AtomicFetchAdd> ||
                          std::is_same_v<T, Expr::AtomicCas> ||
                          std::is_same_v<T, Expr::Spawn> ||
                          std::is_same_v<T, Expr::Join>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.op == UnaryOp::BitNot) return true;
                return node.operand && expr_uses_v4(*node.operand);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.op == BinaryOp::Rem || node.op == BinaryOp::BitAnd ||
                    node.op == BinaryOp::BitOr || node.op == BinaryOp::BitXor ||
                    node.op == BinaryOp::Shl || node.op == BinaryOp::Shr) {
                    return true;
                }
                return (node.lhs && expr_uses_v4(*node.lhs)) ||
                       (node.rhs && expr_uses_v4(*node.rhs));
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                for (const auto& a : node.args) {
                    if (expr_uses_v4(a)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& fv : node.field_values) {
                    if (expr_uses_v4(fv)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_uses_v4(*node.base);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload && expr_uses_v4(*node.payload);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                return is_v4_type(node.ok_type) || is_v4_type(node.err_type) ||
                       (node.value && expr_uses_v4(*node.value));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice && expr_uses_v4(*node.slice);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_uses_v4(*node.slice)) ||
                       (node.index && expr_uses_v4(*node.index));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return node.operand && expr_uses_v4(*node.operand);
            } else {
                return false;
            }
        },
        expr.node);
}

bool stmts_use_v4(const std::vector<Stmt>& stmts) noexcept {
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::SliceSet> ||
                              std::is_same_v<T, Stmt::SliceCopy> ||
                              std::is_same_v<T, Stmt::SliceStoreLe> ||
                              std::is_same_v<T, Stmt::AtomicStore> ||
                              std::is_same_v<T, Stmt::WithLock>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return is_v4_type(node.type) || (node.init.has_value() && expr_uses_v4(*node.init));
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    return expr_uses_v4(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v4(node.cond) || stmts_use_v4(node.then_body) ||
                           stmts_use_v4(node.else_body);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v4(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v4(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v4(*node.decreases)) return true;
                    return stmts_use_v4(node.body);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v4(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v4(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet>) {
                    return expr_uses_v4(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::DerefAssign>) {
                    return expr_uses_v4(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_uses_v4(node.scrutinee)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_use_v4(arm.body)) return true;
                    }
                    return false;
                } else {
                    return false;
                }
            },
            s.node);
        if (found) {
            return true;
        }
    }
    return false;
}

bool expr_uses_v3(const Expr& expr) noexcept {
    return std::visit(
        [](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool> ||
                          std::is_same_v<T, Expr::LitI32> ||
                          std::is_same_v<T, Expr::LitI64> ||
                          std::is_same_v<T, Expr::LitStrZ> ||
                          std::is_same_v<T, Expr::Var>) {
                return false;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand && expr_uses_v3(*node.operand);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_uses_v3(*node.lhs)) ||
                       (node.rhs && expr_uses_v3(*node.rhs));
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                for (const auto& a : node.args) {
                    if (expr_uses_v3(a)) {
                        return true;
                    }
                }
                return false;
            } else {
                return true;
            }
        },
        expr.node);
}

bool stmts_use_v3(const std::vector<Stmt>& stmts) noexcept {
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return is_v3_type(node.type) || (node.init.has_value() && expr_uses_v3(*node.init));
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    return expr_uses_v3(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v3(node.cond) || stmts_use_v3(node.then_body) ||
                           stmts_use_v3(node.else_body);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v3(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v3(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v3(*node.decreases)) return true;
                    return stmts_use_v3(node.body);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v3(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v3(node.expr);
                } else {
                    return true;
                }
            },
            s.node);
        if (found) {
            return true;
        }
    }
    return false;
}

bool stmts_contain_while(const std::vector<Stmt>& stmts) noexcept {
    for (const auto& s : stmts) {
        if (std::holds_alternative<Stmt::While>(s.node)) {
            return true;
        }
        if (const auto* if_s = std::get_if<Stmt::If>(&s.node)) {
            if (stmts_contain_while(if_s->then_body) || stmts_contain_while(if_s->else_body)) {
                return true;
            }
        }
        if (const auto* match_s = std::get_if<Stmt::Match>(&s.node)) {
            for (const auto& arm : match_s->arms) {
                if (stmts_contain_while(arm.body)) {
                    return true;
                }
            }
        }
        if (const auto* lock_s = std::get_if<Stmt::WithLock>(&s.node)) {
            if (stmts_contain_while(lock_s->body)) {
                return true;
            }
        }
    }
    return false;
}

constexpr bool is_ident_start_char(char c) noexcept {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
}

constexpr bool is_ident_cont_char(char c) noexcept {
    return is_ident_start_char(c) || (c >= '0' && c <= '9');
}

constexpr bool is_simple_ident(std::string_view s) noexcept {
    if (s.empty() || !is_ident_start_char(s[0])) {
        return false;
    }
    for (size_t i = 1; i < s.size(); ++i) {
        if (!is_ident_cont_char(s[i])) {
            return false;
        }
    }
    return true;
}

bool is_valid_type_name_token(std::string_view s) noexcept {
    if (s.find("::") != std::string_view::npos) {
        const auto q = split_qualified_name(s);
        return q.has_value() && is_simple_ident(q->alias) && is_simple_ident(q->local);
    }
    return is_simple_ident(s);
}

std::string_view trim_ws(std::string_view s) noexcept {
    while (!s.empty() && (s.front() == ' ' || s.front() == '\t' || s.front() == '\n' || s.front() == '\r')) {
        s.remove_prefix(1);
    }
    while (!s.empty() && (s.back() == ' ' || s.back() == '\t' || s.back() == '\n' || s.back() == '\r')) {
        s.remove_suffix(1);
    }
    return s;
}

std::optional<TelosType> parse_type_string_impl(std::string_view raw, uint32_t depth) noexcept {
    if (depth > kMaxTypeDepth) {
        return std::nullopt;
    }
    const std::string_view s = trim_ws(raw);
    if (s.empty()) {
        return std::nullopt;
    }
    if (s == "void")          return TelosType{TypeKind::Void};
    if (s == "bool")          return TelosType{TypeKind::Bool};
    if (s == "i32")           return TelosType{TypeKind::I32};
    if (s == "i64")           return TelosType{TypeKind::I64};
    if (s == "u8")            return TelosType{TypeKind::U8};
    if (s == "str_z")         return TelosType{TypeKind::StrZ};
    if (s == "u32")           return TelosType{TypeKind::U32};
    if (s == "u64")           return TelosType{TypeKind::U64};
    if (s == "f32")           return TelosType{TypeKind::F32};
    if (s == "f64")           return TelosType{TypeKind::F64};
    if (s == "struct")        return TelosType{TypeKind::Struct};
    if (s == "enum")          return TelosType{TypeKind::Enum};
    if (s == "result")        return TelosType{TypeKind::Result};
    if (s == "slice")         return TelosType{TypeKind::Slice};
    if (s == "own")           return TelosType{TypeKind::Own};
    if (s == "ref")           return TelosType{TypeKind::Ref};
    if (s == "mut_ref")       return TelosType{TypeKind::MutRef};
    if (s == "handle")        return TelosType{TypeKind::Handle};
    if (s == "mut_slice")     return TelosType{TypeKind::MutSlice};
    if (s == "box")           return TelosType{TypeKind::Box};
    if (s == "buf")           return TelosType{TypeKind::Buf};
    if (s == "mutex")         return TelosType{TypeKind::Mutex};
    if (s == "atomic")        return TelosType{TypeKind::Atomic};
    if (s == "thread_handle") return TelosType{TypeKind::ThreadHandle};
    if (s == "type_param")    return TelosType{TypeKind::TypeParam};
    if (s == "type_app")      return TelosType{TypeKind::TypeApp};
    if (s == "arena")         return TelosType{TypeKind::Arena};
    if (s == "condvar")       return TelosType{TypeKind::CondVar};
    if (s == "rwlock")        return TelosType{TypeKind::RwLock};
    if (s == "arc")           return TelosType{TypeKind::Arc};
    if (s == "fn_ptr")        return TelosType{TypeKind::FnPtr};

    if (s.starts_with("type_param:")) {
        const std::string_view name = s.substr(11);
        if (!is_simple_ident(name)) {
            return std::nullopt;
        }
        return TelosType::make_type_param(std::string(name));
    }
    if (s.starts_with("type_app:")) {
        const std::string_view rest = s.substr(9);
        const size_t lt_pos = rest.find('<');
        if (lt_pos == std::string_view::npos || rest.back() != '>') {
            return std::nullopt;
        }
        const std::string_view tname = trim_ws(rest.substr(0, lt_pos));
        if (!is_valid_type_name_token(tname)) {
            return std::nullopt;
        }
        const std::string_view inner = trim_ws(rest.substr(lt_pos + 1, rest.size() - lt_pos - 2));
        if (inner.empty()) {
            return std::nullopt;
        }
        std::vector<TelosType> args;
        uint32_t angle_depth = 0;
        size_t seg_start = 0;
        for (size_t i = 0; i <= inner.size(); ++i) {
            const bool at_end = (i == inner.size());
            if (!at_end && inner[i] == '<') {
                ++angle_depth;
            } else if (!at_end && inner[i] == '>') {
                if (angle_depth == 0) return std::nullopt;
                --angle_depth;
            } else if (at_end || (inner[i] == ',' && angle_depth == 0)) {
                auto parsed_arg = parse_type_string_impl(inner.substr(seg_start, i - seg_start), depth + 1);
                if (!parsed_arg.has_value()) {
                    return std::nullopt;
                }
                args.push_back(std::move(*parsed_arg));
                seg_start = i + 1;
            }
        }
        if (angle_depth != 0 || args.empty()) {
            return std::nullopt;
        }
        return TelosType::make_type_app(std::string(tname), std::move(args));
    }

    if (s.starts_with("struct:")) {
        const std::string_view name = s.substr(7);
        if (!is_valid_type_name_token(name)) {
            return std::nullopt;
        }
        return TelosType::make_struct(std::string(name));
    }
    if (s.starts_with("enum:")) {
        const std::string_view name = s.substr(5);
        if (!is_valid_type_name_token(name)) {
            return std::nullopt;
        }
        return TelosType::make_enum(std::string(name));
    }

    const size_t lt = s.find('<');
    if (lt != std::string_view::npos) {
        if (s.back() != '>') {
            return std::nullopt;
        }
        const std::string_view head = trim_ws(s.substr(0, lt));
        const std::string_view inner = trim_ws(s.substr(lt + 1, s.size() - lt - 2));
        if (inner.empty()) {
            return std::nullopt;
        }
        if (head == "handle") {
            if (!is_simple_ident(inner)) {
                return std::nullopt;
            }
            return TelosType::make_handle(std::string(inner));
        }
        if (head == "linear_handle") {
            if (!is_simple_ident(inner)) {
                return std::nullopt;
            }
            return TelosType::make_linear_handle(std::string(inner));
        }
        if (head == "stack_buf") {
            uint32_t angle_depth = 0;
            size_t comma_pos = std::string_view::npos;
            for (size_t i = 0; i < inner.size(); ++i) {
                if (inner[i] == '<') {
                    ++angle_depth;
                } else if (inner[i] == '>') {
                    if (angle_depth == 0) return std::nullopt;
                    --angle_depth;
                } else if (inner[i] == ',' && angle_depth == 0) {
                    if (comma_pos != std::string_view::npos) return std::nullopt;
                    comma_pos = i;
                }
            }
            if (angle_depth != 0 || comma_pos == std::string_view::npos) {
                return std::nullopt;
            }
            const auto elem_t = parse_type_string_impl(inner.substr(0, comma_pos), depth + 1);
            const std::string_view len_sv = trim_ws(inner.substr(comma_pos + 1));
            if (!elem_t.has_value() || len_sv.empty()) {
                return std::nullopt;
            }
            uint64_t len_val = 0;
            for (unsigned char c : len_sv) {
                if (c < '0' || c > '9') return std::nullopt;
                if (len_val > (UINT64_MAX - (c - '0')) / 10) return std::nullopt;
                len_val = len_val * 10 + static_cast<uint64_t>(c - '0');
            }
            return TelosType::make_stack_buf(*elem_t, len_val);
        }
        if (head == "result") {
            uint32_t angle_depth = 0;
            size_t comma_pos = std::string_view::npos;
            for (size_t i = 0; i < inner.size(); ++i) {
                if (inner[i] == '<') {
                    ++angle_depth;
                } else if (inner[i] == '>') {
                    if (angle_depth == 0) return std::nullopt;
                    --angle_depth;
                } else if (inner[i] == ',' && angle_depth == 0) {
                    if (comma_pos != std::string_view::npos) return std::nullopt;
                    comma_pos = i;
                }
            }
            if (angle_depth != 0 || comma_pos == std::string_view::npos) {
                return std::nullopt;
            }
            const auto ok_t = parse_type_string_impl(inner.substr(0, comma_pos), depth + 1);
            const auto err_t = parse_type_string_impl(inner.substr(comma_pos + 1), depth + 1);
            if (!ok_t.has_value() || !err_t.has_value()) {
                return std::nullopt;
            }
            return TelosType::make_result(*ok_t, *err_t);
        }
        const auto elem = parse_type_string_impl(inner, depth + 1);
        if (!elem.has_value()) {
            return std::nullopt;
        }
        if (head == "slice")         return TelosType::make_slice(*elem);
        if (head == "mut_slice")     return TelosType::make_mut_slice(*elem);
        if (head == "own")           return TelosType::make_own(*elem);
        if (head == "ref")           return TelosType::make_ref(*elem);
        if (head == "mut_ref")       return TelosType::make_mut_ref(*elem);
        if (head == "box")           return TelosType::make_box(*elem);
        if (head == "buf")           return TelosType::make_buf(*elem);
        if (head == "mutex")         return TelosType::make_mutex(*elem);
        if (head == "atomic")        return TelosType::make_atomic(*elem);
        if (head == "thread_handle") return TelosType::make_thread_handle(*elem);
        if (head == "rwlock")        return TelosType::make_rwlock(*elem);
        if (head == "arc")           return TelosType::make_arc(*elem);
        if (head == "vec")           return TelosType::make_vec(*elem);
        return std::nullopt;
    }

    // Qualified named type shorthand (e.g. "alias::Bar" inside slice<alias::Bar>)
    if (s.find("::") != std::string_view::npos) {
        const auto q = split_qualified_name(s);
        if (q.has_value() && is_simple_ident(q->alias) && is_simple_ident(q->local)) {
            return TelosType::make_struct(std::string(s));
        }
        return std::nullopt;
    }

    return std::nullopt;
}

bool has_qualified_ref_type(const TelosType& t, uint32_t depth = 0) noexcept {
    if (depth > kMaxTypeDepth) {
        return false;
    }
    if ((t.kind == TypeKind::Struct || t.kind == TypeKind::Enum || t.kind == TypeKind::TypeApp) &&
        t.name.find("::") != std::string::npos) {
        return true;
    }
    if (t.elem && has_qualified_ref_type(*t.elem, depth + 1)) {
        return true;
    }
    if (t.err_type && has_qualified_ref_type(*t.err_type, depth + 1)) {
        return true;
    }
    for (const auto& arg : t.type_args) {
        if (has_qualified_ref_type(arg, depth + 1)) {
            return true;
        }
    }
    for (const auto& fp : t.fn_params) {
        if (has_qualified_ref_type(fp, depth + 1)) {
            return true;
        }
    }
    return false;
}

bool has_v6_type(const TelosType& t, uint32_t depth = 0) noexcept {
    if (depth > kMaxTypeDepth) {
        return false;
    }
    if (t.kind == TypeKind::TypeParam || t.kind == TypeKind::TypeApp) {
        return true;
    }
    if (t.elem && has_v6_type(*t.elem, depth + 1)) {
        return true;
    }
    if (t.err_type && has_v6_type(*t.err_type, depth + 1)) {
        return true;
    }
    for (const auto& arg : t.type_args) {
        if (has_v6_type(arg, depth + 1)) {
            return true;
        }
    }
    return false;
}

bool expr_uses_v6(const Expr& expr, uint32_t depth = 0) noexcept {
    if (depth > 128) {
        return false;
    }
    return std::visit(
        [depth](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Call>) {
                if (!node.type_args.empty()) return true;
                for (const auto& a : node.args) {
                    if (expr_uses_v6(a, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                if (!node.type_args.empty()) return true;
                for (const auto& fv : node.field_values) {
                    if (expr_uses_v6(fv, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) {
                    if (expr_uses_v6(a, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload && expr_uses_v6(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand && expr_uses_v6(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_uses_v6(*node.lhs, depth + 1)) ||
                       (node.rhs && expr_uses_v6(*node.rhs, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_uses_v6(*node.base, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                return has_v6_type(node.ok_type) || has_v6_type(node.err_type) ||
                       (node.value && expr_uses_v6(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice && expr_uses_v6(*node.slice, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_uses_v6(*node.slice, depth + 1)) ||
                       (node.index && expr_uses_v6(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return has_v6_type(node.target_type) ||
                       (node.slice && expr_uses_v6(*node.slice, depth + 1)) ||
                       (node.offset && expr_uses_v6(*node.offset, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice && expr_uses_v6(*node.slice, depth + 1)) ||
                       (node.start && expr_uses_v6(*node.start, depth + 1)) ||
                       (node.len && expr_uses_v6(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return node.operand && expr_uses_v6(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                return has_v6_type(node.target_type) ||
                       (node.operand && expr_uses_v6(*node.operand, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                return has_v6_type(node.elem_type) ||
                       (node.value && expr_uses_v6(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                return has_v6_type(node.elem_type) ||
                       (node.len && expr_uses_v6(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::StackBufZero>) {
                return has_v6_type(node.elem_type);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                return node.cap && expr_uses_v6(*node.cap, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaAlloc>) {
                return has_v6_type(node.elem_type) ||
                       (node.len && expr_uses_v6(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                return node.arena && expr_uses_v6(*node.arena, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_uses_v6(*node.buf, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                return has_v6_type(node.elem_type) ||
                       (node.init && expr_uses_v6(*node.init, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target && expr_uses_v6(*node.target, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                return (node.target && expr_uses_v6(*node.target, depth + 1)) ||
                       (node.delta && expr_uses_v6(*node.delta, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target && expr_uses_v6(*node.target, depth + 1)) ||
                       (node.expected && expr_uses_v6(*node.expected, depth + 1)) ||
                       (node.desired && expr_uses_v6(*node.desired, depth + 1));
            } else {
                return false;
            }
        },
        expr.node);
}

bool stmts_use_v6(const std::vector<Stmt>& stmts, uint32_t depth = 0) noexcept {
    if (depth > 128) {
        return false;
    }
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [depth](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return has_v6_type(node.type) ||
                           (node.init.has_value() && expr_uses_v6(*node.init));
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    return expr_uses_v6(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v6(node.cond) || stmts_use_v6(node.then_body, depth + 1) ||
                           stmts_use_v6(node.else_body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v6(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v6(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v6(*node.decreases)) return true;
                    return stmts_use_v6(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v6(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v6(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    return expr_uses_v6(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_uses_v6(node.scrutinee)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_use_v6(arm.body, depth + 1)) return true;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return expr_uses_v6(node.index) || expr_uses_v6(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    return expr_uses_v6(node.dst) || expr_uses_v6(node.dst_ofs) ||
                           expr_uses_v6(node.src) || expr_uses_v6(node.src_ofs) ||
                           expr_uses_v6(node.len);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    return has_v6_type(node.value_type) ||
                           expr_uses_v6(node.offset) || expr_uses_v6(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_uses_v6(node.target) || expr_uses_v6(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return expr_uses_v6(node.mutex_expr) || stmts_use_v6(node.body, depth + 1);
                } else {
                    return false;
                }
            },
            s.node);
        if (found) {
            return true;
        }
    }
    return false;
}

bool expr_uses_v5(const Expr& expr, uint32_t depth = 0) noexcept {
    if (depth > 128) {
        return false;
    }
    return std::visit(
        [depth](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Var>) {
                return node.name.find("::") != std::string::npos;
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                if (node.callee_id.find("::") != std::string::npos) return true;
                for (const auto& a : node.args) {
                    if (expr_uses_v5(a, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                if (node.type_name.find("::") != std::string::npos) return true;
                for (const auto& fv : node.field_values) {
                    if (expr_uses_v5(fv, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.enum_name.find("::") != std::string::npos) return true;
                return node.payload && expr_uses_v5(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Borrow> ||
                                 std::is_same_v<T, Expr::BorrowMut> ||
                                 std::is_same_v<T, Expr::BufAsSlice> ||
                                 std::is_same_v<T, Expr::BufAsMutSlice>) {
                return node.var_name.find("::") != std::string::npos;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand && expr_uses_v5(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_uses_v5(*node.lhs, depth + 1)) ||
                       (node.rhs && expr_uses_v5(*node.rhs, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_uses_v5(*node.base, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr>) {
                return has_qualified_ref_type(node.ok_type) || has_qualified_ref_type(node.err_type) ||
                       (node.value && expr_uses_v5(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice && expr_uses_v5(*node.slice, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_uses_v5(*node.slice, depth + 1)) ||
                       (node.index && expr_uses_v5(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice> ||
                                 std::is_same_v<T, Expr::SliceLoadLe> ||
                                 std::is_same_v<T, Expr::BitCast>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                return node.operand && expr_uses_v5(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                return has_qualified_ref_type(node.target_type) ||
                       (node.operand && expr_uses_v5(*node.operand, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                return has_qualified_ref_type(node.elem_type) ||
                       (node.value && expr_uses_v5(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                return has_qualified_ref_type(node.elem_type) ||
                       (node.len && expr_uses_v5(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_uses_v5(*node.buf, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                return has_qualified_ref_type(node.elem_type) ||
                       (node.init && expr_uses_v5(*node.init, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target && expr_uses_v5(*node.target, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                return (node.target && expr_uses_v5(*node.target, depth + 1)) ||
                       (node.delta && expr_uses_v5(*node.delta, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target && expr_uses_v5(*node.target, depth + 1)) ||
                       (node.expected && expr_uses_v5(*node.expected, depth + 1)) ||
                       (node.desired && expr_uses_v5(*node.desired, depth + 1));
            } else {
                return false;
            }
        },
        expr.node);
}

bool stmts_use_v5(const std::vector<Stmt>& stmts, uint32_t depth = 0) noexcept {
    if (depth > 128) {
        return false;
    }
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [depth](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return has_qualified_ref_type(node.type) ||
                           (node.init.has_value() && expr_uses_v5(*node.init));
                } else if constexpr (std::is_same_v<T, Stmt::Assign>) {
                    return node.name.find("::") != std::string::npos || expr_uses_v5(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v5(node.cond) || stmts_use_v5(node.then_body, depth + 1) ||
                           stmts_use_v5(node.else_body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v5(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v5(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v5(*node.decreases)) return true;
                    return stmts_use_v5(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v5(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v5(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    return node.var_name.find("::") != std::string::npos || expr_uses_v5(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_uses_v5(node.scrutinee)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_use_v5(arm.body, depth + 1)) return true;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return node.var_name.find("::") != std::string::npos ||
                           expr_uses_v5(node.index) || expr_uses_v5(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy> ||
                                     std::is_same_v<T, Stmt::SliceStoreLe>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_uses_v5(node.target) || expr_uses_v5(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return expr_uses_v5(node.mutex_expr) || stmts_use_v5(node.body, depth + 1);
                } else {
                    return false;
                }
            },
            s.node);
        if (found) {
            return true;
        }
    }
    return false;
}

bool has_v7_type(const TelosType& t, uint32_t depth = 0) noexcept {
    if (depth > kMaxTypeDepth) {
        return false;
    }
    if (t.kind == TypeKind::StackBuf || t.kind == TypeKind::Arena ||
        (t.kind == TypeKind::Handle && t.is_linear)) {
        return true;
    }
    if (t.elem && has_v7_type(*t.elem, depth + 1)) {
        return true;
    }
    if (t.err_type && has_v7_type(*t.err_type, depth + 1)) {
        return true;
    }
    for (const auto& arg : t.type_args) {
        if (has_v7_type(arg, depth + 1)) {
            return true;
        }
    }
    return false;
}

bool expr_uses_v7(const Expr& expr, uint32_t depth = 0) noexcept {
    if (depth > 128) {
        return false;
    }
    return std::visit(
        [depth](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::StackBufZero> ||
                          std::is_same_v<T, Expr::ArenaCreate> ||
                          std::is_same_v<T, Expr::ArenaAlloc> ||
                          std::is_same_v<T, Expr::ArenaUsed> ||
                          std::is_same_v<T, Expr::ArenaCap>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc>) {
                return node.align_bytes > 0 || has_v7_type(node.elem_type) ||
                       (node.len && expr_uses_v7(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) {
                    if (expr_uses_v7(a, depth + 1)) return true;
                }
                if constexpr (std::is_same_v<T, Expr::Call>) {
                    for (const auto& ta : node.type_args) {
                        if (has_v7_type(ta)) return true;
                    }
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& ta : node.type_args) {
                    if (has_v7_type(ta)) return true;
                }
                for (const auto& fv : node.field_values) {
                    if (expr_uses_v7(fv, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload && expr_uses_v7(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Unary> || std::is_same_v<T, Expr::Deref>) {
                return node.operand && expr_uses_v7(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_uses_v7(*node.lhs, depth + 1)) ||
                       (node.rhs && expr_uses_v7(*node.rhs, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_uses_v7(*node.base, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> || std::is_same_v<T, Expr::ErrExpr>) {
                return has_v7_type(node.ok_type) || has_v7_type(node.err_type) ||
                       (node.value && expr_uses_v7(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice && expr_uses_v7(*node.slice, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_uses_v7(*node.slice, depth + 1)) ||
                       (node.index && expr_uses_v7(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return has_v7_type(node.target_type) ||
                       (node.slice && expr_uses_v7(*node.slice, depth + 1)) ||
                       (node.offset && expr_uses_v7(*node.offset, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice && expr_uses_v7(*node.slice, depth + 1)) ||
                       (node.start && expr_uses_v7(*node.start, depth + 1)) ||
                       (node.len && expr_uses_v7(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Cast> || std::is_same_v<T, Expr::BitCast>) {
                return has_v7_type(node.target_type) ||
                       (node.operand && expr_uses_v7(*node.operand, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                return has_v7_type(node.elem_type) ||
                       (node.value && expr_uses_v7(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_uses_v7(*node.buf, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> || std::is_same_v<T, Expr::AtomicNew>) {
                return has_v7_type(node.elem_type) ||
                       (node.init && expr_uses_v7(*node.init, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target && expr_uses_v7(*node.target, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                return (node.target && expr_uses_v7(*node.target, depth + 1)) ||
                       (node.delta && expr_uses_v7(*node.delta, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target && expr_uses_v7(*node.target, depth + 1)) ||
                       (node.expected && expr_uses_v7(*node.expected, depth + 1)) ||
                       (node.desired && expr_uses_v7(*node.desired, depth + 1));
            } else {
                return false;
            }
        },
        expr.node);
}

bool stmts_use_v7(const std::vector<Stmt>& stmts, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [depth](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return has_v7_type(node.type) ||
                           (node.init.has_value() && expr_uses_v7(*node.init));
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    return expr_uses_v7(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v7(node.cond) || stmts_use_v7(node.then_body, depth + 1) ||
                           stmts_use_v7(node.else_body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v7(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v7(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v7(*node.decreases)) return true;
                    return stmts_use_v7(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v7(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v7(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_uses_v7(node.scrutinee)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_use_v7(arm.body, depth + 1)) return true;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return expr_uses_v7(node.index) || expr_uses_v7(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    return expr_uses_v7(node.dst) || expr_uses_v7(node.dst_ofs) ||
                           expr_uses_v7(node.src) || expr_uses_v7(node.src_ofs) ||
                           expr_uses_v7(node.len);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    return has_v7_type(node.value_type) ||
                           expr_uses_v7(node.offset) || expr_uses_v7(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_uses_v7(node.target) || expr_uses_v7(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return expr_uses_v7(node.mutex_expr) || stmts_use_v7(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::ArenaReset>) {
                    return true;
                } else {
                    return false;
                }
            },
            s.node);
        if (found) return true;
    }
    return false;
}

bool has_v8_type(const TelosType& t, uint32_t depth = 0) noexcept {
    if (depth > kMaxTypeDepth) {
        return false;
    }
    if (t.kind == TypeKind::FnPtr || t.kind == TypeKind::CondVar ||
        t.kind == TypeKind::RwLock || t.kind == TypeKind::Arc) {
        return true;
    }
    if (t.elem && has_v8_type(*t.elem, depth + 1)) {
        return true;
    }
    if (t.err_type && has_v8_type(*t.err_type, depth + 1)) {
        return true;
    }
    for (const auto& arg : t.type_args) {
        if (has_v8_type(arg, depth + 1)) {
            return true;
        }
    }
    for (const auto& fp : t.fn_params) {
        if (has_v8_type(fp, depth + 1)) {
            return true;
        }
    }
    return false;
}

bool expr_uses_v8(const Expr& expr, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    return std::visit(
        [depth](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::FnAddr> ||
                          std::is_same_v<T, Expr::FnPtrNull> ||
                          std::is_same_v<T, Expr::FnPtrIsNull> ||
                          std::is_same_v<T, Expr::CallIndirect> ||
                          std::is_same_v<T, Expr::CondVarNew> ||
                          std::is_same_v<T, Expr::CondVarWaitTimeout> ||
                          std::is_same_v<T, Expr::RwLockNew> ||
                          std::is_same_v<T, Expr::ArcNew> ||
                          std::is_same_v<T, Expr::ArcClone> ||
                          std::is_same_v<T, Expr::ArcDeref> ||
                          std::is_same_v<T, Expr::ArcStrongCount> ||
                          std::is_same_v<T, Expr::ClockMonotonicNs> ||
                          std::is_same_v<T, Expr::ClockRealtimeNs>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) {
                    if (expr_uses_v8(a, depth + 1)) return true;
                }
                if constexpr (std::is_same_v<T, Expr::Call>) {
                    for (const auto& ta : node.type_args) {
                        if (has_v8_type(ta)) return true;
                    }
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& ta : node.type_args) {
                    if (has_v8_type(ta)) return true;
                }
                for (const auto& fv : node.field_values) {
                    if (expr_uses_v8(fv, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload && expr_uses_v8(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Unary> || std::is_same_v<T, Expr::Deref>) {
                return node.operand && expr_uses_v8(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_uses_v8(*node.lhs, depth + 1)) ||
                       (node.rhs && expr_uses_v8(*node.rhs, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_uses_v8(*node.base, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> || std::is_same_v<T, Expr::ErrExpr>) {
                return has_v8_type(node.ok_type) || has_v8_type(node.err_type) ||
                       (node.value && expr_uses_v8(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice && expr_uses_v8(*node.slice, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_uses_v8(*node.slice, depth + 1)) ||
                       (node.index && expr_uses_v8(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return has_v8_type(node.target_type) ||
                       (node.slice && expr_uses_v8(*node.slice, depth + 1)) ||
                       (node.offset && expr_uses_v8(*node.offset, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice && expr_uses_v8(*node.slice, depth + 1)) ||
                       (node.start && expr_uses_v8(*node.start, depth + 1)) ||
                       (node.len && expr_uses_v8(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Cast> || std::is_same_v<T, Expr::BitCast>) {
                return has_v8_type(node.target_type) ||
                       (node.operand && expr_uses_v8(*node.operand, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BoxNew>) {
                return has_v8_type(node.elem_type) ||
                       (node.value && expr_uses_v8(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc> || std::is_same_v<T, Expr::ArenaAlloc>) {
                return has_v8_type(node.elem_type) ||
                       (node.len && expr_uses_v8(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                return node.cap && expr_uses_v8(*node.cap, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> || std::is_same_v<T, Expr::ArenaCap>) {
                return node.arena && expr_uses_v8(*node.arena, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_uses_v8(*node.buf, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> || std::is_same_v<T, Expr::AtomicNew>) {
                return has_v8_type(node.elem_type) ||
                       (node.init && expr_uses_v8(*node.init, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target && expr_uses_v8(*node.target, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                return (node.target && expr_uses_v8(*node.target, depth + 1)) ||
                       (node.delta && expr_uses_v8(*node.delta, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target && expr_uses_v8(*node.target, depth + 1)) ||
                       (node.expected && expr_uses_v8(*node.expected, depth + 1)) ||
                       (node.desired && expr_uses_v8(*node.desired, depth + 1));
            } else {
                return false;
            }
        },
        expr.node);
}

bool stmts_use_v8(const std::vector<Stmt>& stmts, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [depth](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::CondVarWait> ||
                              std::is_same_v<T, Stmt::CondVarNotify> ||
                              std::is_same_v<T, Stmt::WithReadLock> ||
                              std::is_same_v<T, Stmt::WithWriteLock>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return has_v8_type(node.type) ||
                           (node.init.has_value() && expr_uses_v8(*node.init));
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    return expr_uses_v8(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v8(node.cond) || stmts_use_v8(node.then_body, depth + 1) ||
                           stmts_use_v8(node.else_body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v8(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v8(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v8(*node.decreases)) return true;
                    return stmts_use_v8(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v8(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v8(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_uses_v8(node.scrutinee)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_use_v8(arm.body, depth + 1)) return true;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return expr_uses_v8(node.index) || expr_uses_v8(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    return expr_uses_v8(node.dst) || expr_uses_v8(node.dst_ofs) ||
                           expr_uses_v8(node.src) || expr_uses_v8(node.src_ofs) ||
                           expr_uses_v8(node.len);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    return has_v8_type(node.value_type) ||
                           expr_uses_v8(node.offset) || expr_uses_v8(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_uses_v8(node.target) || expr_uses_v8(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return expr_uses_v8(node.mutex_expr) || stmts_use_v8(node.body, depth + 1);
                } else {
                    return false;
                }
            },
            s.node);
        if (found) return true;
    }
    return false;
}

bool has_v9_type(const TelosType& t, uint32_t depth = 0) noexcept {
    if (depth > kMaxTypeDepth) return false;
    if (t.kind == TypeKind::Vec) return true;
    if (t.elem && has_v9_type(*t.elem, depth + 1)) return true;
    if (t.err_type && has_v9_type(*t.err_type, depth + 1)) return true;
    for (const auto& arg : t.type_args) {
        if (has_v9_type(arg, depth + 1)) return true;
    }
    for (const auto& fp : t.fn_params) {
        if (has_v9_type(fp, depth + 1)) return true;
    }
    return false;
}

bool expr_uses_v9(const Expr& expr, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    return std::visit(
        [depth](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::VecNew> ||
                          std::is_same_v<T, Expr::VecLen> ||
                          std::is_same_v<T, Expr::VecCap> ||
                          std::is_same_v<T, Expr::VecPush> ||
                          std::is_same_v<T, Expr::VecPop> ||
                          std::is_same_v<T, Expr::VecGet> ||
                          std::is_same_v<T, Expr::VecBorrow> ||
                          std::is_same_v<T, Expr::VecBorrowMut> ||
                          std::is_same_v<T, Expr::VecRemove> ||
                          std::is_same_v<T, Expr::VecAsSlice> ||
                          std::is_same_v<T, Expr::VecAsMutSlice> ||
                          std::is_same_v<T, Expr::ArcNewWithDrop> ||
                          std::is_same_v<T, Expr::ArcIntoRaw> ||
                          std::is_same_v<T, Expr::ArcFromRaw> ||
                          std::is_same_v<T, Expr::ArcBorrowRaw> ||
                          std::is_same_v<T, Expr::ArcCloneRaw> ||
                          std::is_same_v<T, Expr::AtomicFetchSub> ||
                          std::is_same_v<T, Expr::AtomicSwap> ||
                          std::is_same_v<T, Expr::HandleNull> ||
                          std::is_same_v<T, Expr::HandleIsNull> ||
                          std::is_same_v<T, Expr::RawPtrAsSlice> ||
                          std::is_same_v<T, Expr::RawPtrAsMutSlice> ||
                          std::is_same_v<T, Expr::SliceAsRawPtr> ||
                          std::is_same_v<T, Expr::OsErrnoGet> ||
                          std::is_same_v<T, Expr::CpuCount> ||
                          std::is_same_v<T, Expr::AlignedAllocBytes>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) {
                    if (expr_uses_v9(a, depth + 1)) return true;
                }
                if constexpr (std::is_same_v<T, Expr::Call>) {
                    for (const auto& ta : node.type_args) {
                        if (has_v9_type(ta)) return true;
                    }
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee && expr_uses_v9(*node.callee, depth + 1)) return true;
                for (const auto& a : node.args) {
                    if (expr_uses_v9(a, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& ta : node.type_args) {
                    if (has_v9_type(ta)) return true;
                }
                for (const auto& fv : node.field_values) {
                    if (expr_uses_v9(fv, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload && expr_uses_v9(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Unary> || std::is_same_v<T, Expr::Deref> ||
                                 std::is_same_v<T, Expr::FnPtrIsNull>) {
                return node.operand && expr_uses_v9(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_uses_v9(*node.lhs, depth + 1)) ||
                       (node.rhs && expr_uses_v9(*node.rhs, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_uses_v9(*node.base, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> || std::is_same_v<T, Expr::ErrExpr>) {
                return has_v9_type(node.ok_type) || has_v9_type(node.err_type) ||
                       (node.value && expr_uses_v9(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                return node.slice && expr_uses_v9(*node.slice, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_uses_v9(*node.slice, depth + 1)) ||
                       (node.index && expr_uses_v9(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return has_v9_type(node.target_type) ||
                       (node.slice && expr_uses_v9(*node.slice, depth + 1)) ||
                       (node.offset && expr_uses_v9(*node.offset, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice && expr_uses_v9(*node.slice, depth + 1)) ||
                       (node.start && expr_uses_v9(*node.start, depth + 1)) ||
                       (node.len && expr_uses_v9(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Cast> || std::is_same_v<T, Expr::BitCast>) {
                return has_v9_type(node.target_type) ||
                       (node.operand && expr_uses_v9(*node.operand, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BoxNew> || std::is_same_v<T, Expr::ArcNew>) {
                return has_v9_type(node.elem_type) ||
                       (node.value && expr_uses_v9(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc> || std::is_same_v<T, Expr::ArenaAlloc>) {
                return has_v9_type(node.elem_type) ||
                       (node.len && expr_uses_v9(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                return node.cap && expr_uses_v9(*node.cap, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> || std::is_same_v<T, Expr::ArenaCap>) {
                return node.arena && expr_uses_v9(*node.arena, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_uses_v9(*node.buf, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> || std::is_same_v<T, Expr::RwLockNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                return has_v9_type(node.elem_type) ||
                       (node.init && expr_uses_v9(*node.init, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target && expr_uses_v9(*node.target, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd>) {
                return (node.target && expr_uses_v9(*node.target, depth + 1)) ||
                       (node.delta && expr_uses_v9(*node.delta, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target && expr_uses_v9(*node.target, depth + 1)) ||
                       (node.expected && expr_uses_v9(*node.expected, depth + 1)) ||
                       (node.desired && expr_uses_v9(*node.desired, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> || std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount>) {
                return node.arc && expr_uses_v9(*node.arc, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                return (node.condvar && expr_uses_v9(*node.condvar, depth + 1)) ||
                       (node.mutex && expr_uses_v9(*node.mutex, depth + 1)) ||
                       (node.timeout_ns && expr_uses_v9(*node.timeout_ns, depth + 1));
            } else {
                return false;
            }
        },
        expr.node);
}

bool stmts_use_v9(const std::vector<Stmt>& stmts, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [depth](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::VecSet> ||
                              std::is_same_v<T, Stmt::VecClear> ||
                              std::is_same_v<T, Stmt::OsErrnoSet> ||
                              std::is_same_v<T, Stmt::ThreadYield> ||
                              std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return has_v9_type(node.type) ||
                           (node.init.has_value() && expr_uses_v9(*node.init));
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign>) {
                    return expr_uses_v9(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v9(node.cond) || stmts_use_v9(node.then_body, depth + 1) ||
                           stmts_use_v9(node.else_body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v9(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v9(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v9(*node.decreases)) return true;
                    return stmts_use_v9(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v9(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v9(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_uses_v9(node.scrutinee)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_use_v9(arm.body, depth + 1)) return true;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return expr_uses_v9(node.index) || expr_uses_v9(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    return expr_uses_v9(node.dst) || expr_uses_v9(node.dst_ofs) ||
                           expr_uses_v9(node.src) || expr_uses_v9(node.src_ofs) ||
                           expr_uses_v9(node.len);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    return has_v9_type(node.value_type) ||
                           expr_uses_v9(node.offset) || expr_uses_v9(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_uses_v9(node.target) || expr_uses_v9(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return expr_uses_v9(node.mutex_expr) || stmts_use_v9(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    return expr_uses_v9(node.rwlock_expr) || stmts_use_v9(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    return expr_uses_v9(node.condvar) || expr_uses_v9(node.mutex);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    return expr_uses_v9(node.condvar);
                } else {
                    return false;
                }
            },
            s.node);
        if (found) return true;
    }
    return false;
}

bool expr_uses_v10(const Expr& expr, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    return std::visit(
        [depth](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::StrzAsSlice> ||
                          std::is_same_v<T, Expr::SliceCmp> ||
                          std::is_same_v<T, Expr::SliceEq> ||
                          std::is_same_v<T, Expr::SliceFindByte> ||
                          std::is_same_v<T, Expr::VecReserve> ||
                          std::is_same_v<T, Expr::VecExtendSlice> ||
                          std::is_same_v<T, Expr::SliceLoadBe> ||
                          std::is_same_v<T, Expr::SliceLoadU16>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (node.op == UnaryOp::BitCtz || node.op == UnaryOp::BitClz ||
                    node.op == UnaryOp::BitPopcnt || node.op == UnaryOp::BitBswap) {
                    return true;
                }
                return node.operand && expr_uses_v10(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_uses_v10(*node.lhs, depth + 1)) ||
                       (node.rhs && expr_uses_v10(*node.rhs, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) {
                    if (expr_uses_v10(a, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee && expr_uses_v10(*node.callee, depth + 1)) return true;
                for (const auto& a : node.args) {
                    if (expr_uses_v10(a, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& f : node.field_values) {
                    if (expr_uses_v10(f, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_uses_v10(*node.base, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload && expr_uses_v10(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> || std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew> || std::is_same_v<T, Expr::ArcNew>) {
                return node.value && expr_uses_v10(*node.value, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                return (node.value && expr_uses_v10(*node.value, depth + 1)) ||
                       (node.drop_fn && expr_uses_v10(*node.drop_fn, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen> || std::is_same_v<T, Expr::SliceAsRawPtr>) {
                return node.slice && expr_uses_v10(*node.slice, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_uses_v10(*node.slice, depth + 1)) ||
                       (node.index && expr_uses_v10(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe>) {
                return (node.slice && expr_uses_v10(*node.slice, depth + 1)) ||
                       (node.offset && expr_uses_v10(*node.offset, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice && expr_uses_v10(*node.slice, depth + 1)) ||
                       (node.start && expr_uses_v10(*node.start, depth + 1)) ||
                       (node.len && expr_uses_v10(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Deref> || std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast> || std::is_same_v<T, Expr::FnPtrIsNull> ||
                                 std::is_same_v<T, Expr::HandleIsNull>) {
                return node.operand && expr_uses_v10(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc> || std::is_same_v<T, Expr::ArenaAlloc>) {
                return node.len && expr_uses_v10(*node.len, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                return node.cap && expr_uses_v10(*node.cap, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> || std::is_same_v<T, Expr::ArenaCap>) {
                return node.arena && expr_uses_v10(*node.arena, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_uses_v10(*node.buf, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> || std::is_same_v<T, Expr::RwLockNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                return node.init && expr_uses_v10(*node.init, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target && expr_uses_v10(*node.target, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd> || std::is_same_v<T, Expr::AtomicFetchSub>) {
                return (node.target && expr_uses_v10(*node.target, depth + 1)) ||
                       (node.delta && expr_uses_v10(*node.delta, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                return (node.target && expr_uses_v10(*node.target, depth + 1)) ||
                       (node.value && expr_uses_v10(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target && expr_uses_v10(*node.target, depth + 1)) ||
                       (node.expected && expr_uses_v10(*node.expected, depth + 1)) ||
                       (node.desired && expr_uses_v10(*node.desired, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> || std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount> || std::is_same_v<T, Expr::ArcIntoRaw>) {
                return node.arc && expr_uses_v10(*node.arc, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                 std::is_same_v<T, Expr::ArcCloneRaw>) {
                return node.raw && expr_uses_v10(*node.raw, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                return (node.condvar && expr_uses_v10(*node.condvar, depth + 1)) ||
                       (node.mutex && expr_uses_v10(*node.mutex, depth + 1)) ||
                       (node.timeout_ns && expr_uses_v10(*node.timeout_ns, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> || std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                return node.vec && expr_uses_v10(*node.vec, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                return (node.vec && expr_uses_v10(*node.vec, depth + 1)) ||
                       (node.value && expr_uses_v10(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                return (node.vec && expr_uses_v10(*node.vec, depth + 1)) ||
                       (node.index && expr_uses_v10(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                return (node.ptr && expr_uses_v10(*node.ptr, depth + 1)) ||
                       (node.len && expr_uses_v10(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                return (node.align && expr_uses_v10(*node.align, depth + 1)) ||
                       (node.size && expr_uses_v10(*node.size, depth + 1));
            } else {
                return false;
            }
        },
        expr.node);
}

bool stmts_use_v10(const std::vector<Stmt>& stmts, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [depth](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::SliceFill> ||
                              std::is_same_v<T, Stmt::VecTruncate> ||
                              std::is_same_v<T, Stmt::SliceStoreBe> ||
                              std::is_same_v<T, Stmt::SliceStoreU16> ||
                              std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return node.init.has_value() && expr_uses_v10(*node.init);
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign> ||
                                     std::is_same_v<T, Stmt::OsErrnoSet>) {
                    return expr_uses_v10(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v10(node.cond) || stmts_use_v10(node.then_body, depth + 1) ||
                           stmts_use_v10(node.else_body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v10(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v10(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v10(*node.decreases)) return true;
                    return stmts_use_v10(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v10(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v10(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_uses_v10(node.scrutinee)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_use_v10(arm.body, depth + 1)) return true;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return expr_uses_v10(node.index) || expr_uses_v10(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    return expr_uses_v10(node.dst) || expr_uses_v10(node.dst_ofs) ||
                           expr_uses_v10(node.src) || expr_uses_v10(node.src_ofs) ||
                           expr_uses_v10(node.len);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe>) {
                    return expr_uses_v10(node.offset) || expr_uses_v10(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_uses_v10(node.target) || expr_uses_v10(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return expr_uses_v10(node.mutex_expr) || stmts_use_v10(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    return expr_uses_v10(node.rwlock_expr) || stmts_use_v10(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    return expr_uses_v10(node.condvar) || expr_uses_v10(node.mutex);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    return expr_uses_v10(node.condvar);
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    return expr_uses_v10(node.vec) || expr_uses_v10(node.index) || expr_uses_v10(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    return expr_uses_v10(node.vec);
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    return expr_uses_v10(node.ptr);
                } else {
                    return false;
                }
            },
            s.node);
        if (found) return true;
    }
    return false;
}

bool expr_uses_v11(const Expr& expr, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    return std::visit(
        [depth](const auto& node) -> bool {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::VarAddrMut> ||
                          std::is_same_v<T, Expr::RawPtrOffset> ||
                          std::is_same_v<T, Expr::RawPtrLoadPtr> ||
                          std::is_same_v<T, Expr::RawPtrLoadScalar> ||
                          std::is_same_v<T, Expr::SizeofType>) {
                return true;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                return node.operand && expr_uses_v11(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                return (node.lhs && expr_uses_v11(*node.lhs, depth + 1)) ||
                       (node.rhs && expr_uses_v11(*node.rhs, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Call> || std::is_same_v<T, Expr::Spawn>) {
                for (const auto& a : node.args) {
                    if (expr_uses_v11(a, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::CallIndirect>) {
                if (node.callee && expr_uses_v11(*node.callee, depth + 1)) return true;
                for (const auto& a : node.args) {
                    if (expr_uses_v11(a, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (const auto& f : node.field_values) {
                    if (expr_uses_v11(f, depth + 1)) return true;
                }
                return false;
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                return node.base && expr_uses_v11(*node.base, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                return node.payload && expr_uses_v11(*node.payload, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> || std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew> || std::is_same_v<T, Expr::ArcNew>) {
                return node.value && expr_uses_v11(*node.value, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcNewWithDrop>) {
                return (node.value && expr_uses_v11(*node.value, depth + 1)) ||
                       (node.drop_fn && expr_uses_v11(*node.drop_fn, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLen> || std::is_same_v<T, Expr::SliceAsRawPtr>) {
                return node.slice && expr_uses_v11(*node.slice, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                return (node.slice && expr_uses_v11(*node.slice, depth + 1)) ||
                       (node.index && expr_uses_v11(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe> ||
                                 std::is_same_v<T, Expr::SliceLoadBe> ||
                                 std::is_same_v<T, Expr::SliceLoadU16>) {
                return (node.slice && expr_uses_v11(*node.slice, depth + 1)) ||
                       (node.offset && expr_uses_v11(*node.offset, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                return (node.slice && expr_uses_v11(*node.slice, depth + 1)) ||
                       (node.start && expr_uses_v11(*node.start, depth + 1)) ||
                       (node.len && expr_uses_v11(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::Deref> || std::is_same_v<T, Expr::Cast> ||
                                 std::is_same_v<T, Expr::BitCast> || std::is_same_v<T, Expr::FnPtrIsNull> ||
                                 std::is_same_v<T, Expr::HandleIsNull> || std::is_same_v<T, Expr::StrzAsSlice>) {
                return node.operand && expr_uses_v11(*node.operand, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufAlloc> || std::is_same_v<T, Expr::ArenaAlloc>) {
                return node.len && expr_uses_v11(*node.len, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaCreate>) {
                return node.cap && expr_uses_v11(*node.cap, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> || std::is_same_v<T, Expr::ArenaCap>) {
                return node.arena && expr_uses_v11(*node.arena, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                return node.buf && expr_uses_v11(*node.buf, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::MutexNew> || std::is_same_v<T, Expr::RwLockNew> ||
                                 std::is_same_v<T, Expr::AtomicNew>) {
                return node.init && expr_uses_v11(*node.init, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicLoad>) {
                return node.target && expr_uses_v11(*node.target, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::AtomicFetchAdd> || std::is_same_v<T, Expr::AtomicFetchSub>) {
                return (node.target && expr_uses_v11(*node.target, depth + 1)) ||
                       (node.delta && expr_uses_v11(*node.delta, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicSwap>) {
                return (node.target && expr_uses_v11(*node.target, depth + 1)) ||
                       (node.value && expr_uses_v11(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AtomicCas>) {
                return (node.target && expr_uses_v11(*node.target, depth + 1)) ||
                       (node.expected && expr_uses_v11(*node.expected, depth + 1)) ||
                       (node.desired && expr_uses_v11(*node.desired, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::ArcClone> || std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount> || std::is_same_v<T, Expr::ArcIntoRaw>) {
                return node.arc && expr_uses_v11(*node.arc, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcFromRaw> || std::is_same_v<T, Expr::ArcBorrowRaw> ||
                                 std::is_same_v<T, Expr::ArcCloneRaw>) {
                return node.raw && expr_uses_v11(*node.raw, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::CondVarWaitTimeout>) {
                return (node.condvar && expr_uses_v11(*node.condvar, depth + 1)) ||
                       (node.mutex && expr_uses_v11(*node.mutex, depth + 1)) ||
                       (node.timeout_ns && expr_uses_v11(*node.timeout_ns, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::VecLen> || std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecPop> || std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                return node.vec && expr_uses_v11(*node.vec, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecPush>) {
                return (node.vec && expr_uses_v11(*node.vec, depth + 1)) ||
                       (node.value && expr_uses_v11(*node.value, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::VecGet> || std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut> || std::is_same_v<T, Expr::VecRemove>) {
                return (node.vec && expr_uses_v11(*node.vec, depth + 1)) ||
                       (node.index && expr_uses_v11(*node.index, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::VecReserve>) {
                return (node.vec && expr_uses_v11(*node.vec, depth + 1)) ||
                       (node.additional && expr_uses_v11(*node.additional, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::VecExtendSlice>) {
                return (node.vec && expr_uses_v11(*node.vec, depth + 1)) ||
                       (node.src && expr_uses_v11(*node.src, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::RawPtrAsSlice> || std::is_same_v<T, Expr::RawPtrAsMutSlice>) {
                return (node.ptr && expr_uses_v11(*node.ptr, depth + 1)) ||
                       (node.len && expr_uses_v11(*node.len, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::AlignedAllocBytes>) {
                return (node.align && expr_uses_v11(*node.align, depth + 1)) ||
                       (node.size && expr_uses_v11(*node.size, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> || std::is_same_v<T, Expr::SliceEq>) {
                return (node.a && expr_uses_v11(*node.a, depth + 1)) ||
                       (node.b && expr_uses_v11(*node.b, depth + 1));
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                return (node.slice && expr_uses_v11(*node.slice, depth + 1)) ||
                       (node.needle && expr_uses_v11(*node.needle, depth + 1));
            } else {
                return false;
            }
        },
        expr.node);
}

bool stmts_use_v11(const std::vector<Stmt>& stmts, uint32_t depth = 0) noexcept {
    if (depth > 128) return false;
    for (const auto& s : stmts) {
        const bool found = std::visit(
            [depth](const auto& node) -> bool {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::RawPtrStorePtr> ||
                              std::is_same_v<T, Stmt::RawPtrStoreScalar>) {
                    return true;
                } else if constexpr (std::is_same_v<T, Stmt::Let>) {
                    return node.init.has_value() && expr_uses_v11(*node.init);
                } else if constexpr (std::is_same_v<T, Stmt::Assign> ||
                                     std::is_same_v<T, Stmt::FieldSet> ||
                                     std::is_same_v<T, Stmt::DerefAssign> ||
                                     std::is_same_v<T, Stmt::OsErrnoSet>) {
                    return expr_uses_v11(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    return expr_uses_v11(node.cond) || stmts_use_v11(node.then_body, depth + 1) ||
                           stmts_use_v11(node.else_body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    if (expr_uses_v11(node.cond)) return true;
                    for (const auto& inv : node.invariants) {
                        if (expr_uses_v11(inv)) return true;
                    }
                    if (node.decreases.has_value() && expr_uses_v11(*node.decreases)) return true;
                    return stmts_use_v11(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Return>) {
                    return node.value.has_value() && expr_uses_v11(*node.value);
                } else if constexpr (std::is_same_v<T, Stmt::ExprStmt>) {
                    return expr_uses_v11(node.expr);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    if (expr_uses_v11(node.scrutinee)) return true;
                    for (const auto& arm : node.arms) {
                        if (stmts_use_v11(arm.body, depth + 1)) return true;
                    }
                    return false;
                } else if constexpr (std::is_same_v<T, Stmt::SliceSet>) {
                    return expr_uses_v11(node.index) || expr_uses_v11(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::SliceCopy>) {
                    return expr_uses_v11(node.dst) || expr_uses_v11(node.dst_ofs) ||
                           expr_uses_v11(node.src) || expr_uses_v11(node.src_ofs) ||
                           expr_uses_v11(node.len);
                } else if constexpr (std::is_same_v<T, Stmt::SliceStoreLe> ||
                                     std::is_same_v<T, Stmt::SliceStoreBe> ||
                                     std::is_same_v<T, Stmt::SliceStoreU16>) {
                    return expr_uses_v11(node.offset) || expr_uses_v11(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::AtomicStore>) {
                    return expr_uses_v11(node.target) || expr_uses_v11(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::WithLock>) {
                    return expr_uses_v11(node.mutex_expr) || stmts_use_v11(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    return expr_uses_v11(node.rwlock_expr) || stmts_use_v11(node.body, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarWait>) {
                    return expr_uses_v11(node.condvar) || expr_uses_v11(node.mutex);
                } else if constexpr (std::is_same_v<T, Stmt::CondVarNotify>) {
                    return expr_uses_v11(node.condvar);
                } else if constexpr (std::is_same_v<T, Stmt::VecSet>) {
                    return expr_uses_v11(node.vec) || expr_uses_v11(node.index) || expr_uses_v11(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::VecClear>) {
                    return expr_uses_v11(node.vec);
                } else if constexpr (std::is_same_v<T, Stmt::AlignedFreeBytes>) {
                    return expr_uses_v11(node.ptr);
                } else if constexpr (std::is_same_v<T, Stmt::SliceFill>) {
                    return expr_uses_v11(node.dst) || expr_uses_v11(node.value);
                } else if constexpr (std::is_same_v<T, Stmt::VecTruncate>) {
                    return expr_uses_v11(node.vec) || expr_uses_v11(node.new_len);
                } else if constexpr (std::is_same_v<T, Stmt::ThreadSleepNs>) {
                    return expr_uses_v11(node.ns);
                } else {
                    return false;
                }
            },
            s.node);
        if (found) return true;
    }
    return false;
}

}  // namespace

// ============================================================================
// TelosType
// ============================================================================

TelosType::TelosType(const TelosType& other)
    : kind(other.kind),
      name(other.name),
      elem(other.elem ? std::make_unique<TelosType>(*other.elem) : nullptr),
      err_type(other.err_type ? std::make_unique<TelosType>(*other.err_type) : nullptr),
      type_args(other.type_args),
      fn_params(other.fn_params),
      fn_effects(other.fn_effects),
      array_len(other.array_len),
      is_linear(other.is_linear) {}

TelosType& TelosType::operator=(const TelosType& other) {
    if (this != &other) {
        kind = other.kind;
        name = other.name;
        elem = other.elem ? std::make_unique<TelosType>(*other.elem) : nullptr;
        err_type = other.err_type ? std::make_unique<TelosType>(*other.err_type) : nullptr;
        type_args = other.type_args;
        fn_params = other.fn_params;
        fn_effects = other.fn_effects;
        array_len = other.array_len;
        is_linear = other.is_linear;
    }
    return *this;
}

bool TelosType::operator==(const TelosType& other) const {
    return kind == other.kind && name == other.name &&
           type_ptr_equal(elem, other.elem) &&
           type_ptr_equal(err_type, other.err_type) &&
           type_args == other.type_args &&
           fn_params == other.fn_params &&
           fn_effects == other.fn_effects &&
           array_len == other.array_len &&
           is_linear == other.is_linear;
}

TelosType TelosType::make_struct(std::string n) {
    TelosType t;
    t.kind = TypeKind::Struct;
    t.name = std::move(n);
    return t;
}

TelosType TelosType::make_enum(std::string n) {
    TelosType t;
    t.kind = TypeKind::Enum;
    t.name = std::move(n);
    return t;
}

TelosType TelosType::make_result(TelosType ok_t, TelosType err_t) {
    TelosType t;
    t.kind = TypeKind::Result;
    t.elem = std::make_unique<TelosType>(std::move(ok_t));
    t.err_type = std::make_unique<TelosType>(std::move(err_t));
    return t;
}

TelosType TelosType::make_slice(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Slice;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_own(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Own;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_ref(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Ref;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_mut_ref(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::MutRef;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_handle(std::string tag) {
    TelosType t;
    t.kind = TypeKind::Handle;
    t.name = std::move(tag);
    return t;
}

TelosType TelosType::make_linear_handle(std::string tag) {
    TelosType t;
    t.kind = TypeKind::Handle;
    t.name = std::move(tag);
    t.is_linear = true;
    return t;
}

TelosType TelosType::make_mut_slice(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::MutSlice;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_box(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Box;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_buf(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Buf;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_stack_buf(TelosType elem_t, uint64_t len) {
    TelosType t;
    t.kind = TypeKind::StackBuf;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    t.array_len = len;
    return t;
}

TelosType TelosType::make_mutex(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Mutex;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_atomic(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Atomic;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_thread_handle(TelosType ret_t) {
    TelosType t;
    t.kind = TypeKind::ThreadHandle;
    t.elem = std::make_unique<TelosType>(std::move(ret_t));
    return t;
}

TelosType TelosType::make_type_param(std::string n) {
    TelosType t;
    t.kind = TypeKind::TypeParam;
    t.name = std::move(n);
    return t;
}

TelosType TelosType::make_type_app(std::string n, std::vector<TelosType> args) {
    TelosType t;
    t.kind = TypeKind::TypeApp;
    t.name = std::move(n);
    t.type_args = std::move(args);
    return t;
}

TelosType TelosType::make_fn_ptr(std::vector<TelosType> params,
                                 TelosType ret_t,
                                 uint32_t effects) {
    TelosType t;
    t.kind = TypeKind::FnPtr;
    t.fn_params = std::move(params);
    t.elem = std::make_unique<TelosType>(std::move(ret_t));
    t.fn_effects = effects;
    return t;
}

TelosType TelosType::make_condvar() {
    return TelosType{TypeKind::CondVar};
}

TelosType TelosType::make_rwlock(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::RwLock;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_arc(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Arc;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

TelosType TelosType::make_vec(TelosType elem_t) {
    TelosType t;
    t.kind = TypeKind::Vec;
    t.elem = std::make_unique<TelosType>(std::move(elem_t));
    return t;
}

// ============================================================================
// Expr
// ============================================================================

bool Expr::Unary::operator==(const Unary& other) const {
    return op == other.op && expr_ptr_equal(operand, other.operand);
}

bool Expr::Binary::operator==(const Binary& other) const {
    return op == other.op && expr_ptr_equal(lhs, other.lhs) && expr_ptr_equal(rhs, other.rhs);
}

bool Expr::Call::operator==(const Call& other) const {
    return callee_id == other.callee_id && args == other.args && type_args == other.type_args;
}

bool Expr::StructInit::operator==(const StructInit& other) const {
    return type_name == other.type_name && field_values == other.field_values &&
           type_args == other.type_args;
}

bool Expr::FieldGet::operator==(const FieldGet& other) const {
    return field_name == other.field_name && expr_ptr_equal(base, other.base);
}

bool Expr::EnumInit::operator==(const EnumInit& other) const {
    return enum_name == other.enum_name && variant_name == other.variant_name &&
           expr_ptr_equal(payload, other.payload);
}

bool Expr::OkExpr::operator==(const OkExpr& other) const {
    return ok_type == other.ok_type && err_type == other.err_type &&
           expr_ptr_equal(value, other.value);
}

bool Expr::ErrExpr::operator==(const ErrExpr& other) const {
    return ok_type == other.ok_type && err_type == other.err_type &&
           expr_ptr_equal(value, other.value);
}

bool Expr::SliceLen::operator==(const SliceLen& other) const {
    return expr_ptr_equal(slice, other.slice);
}

bool Expr::SliceIndex::operator==(const SliceIndex& other) const {
    return expr_ptr_equal(slice, other.slice) && expr_ptr_equal(index, other.index);
}

bool Expr::SubSlice::operator==(const SubSlice& other) const {
    return expr_ptr_equal(slice, other.slice) && expr_ptr_equal(start, other.start) &&
           expr_ptr_equal(len, other.len);
}

bool Expr::SliceLoadLe::operator==(const SliceLoadLe& other) const {
    return target_type == other.target_type &&
           expr_ptr_equal(slice, other.slice) && expr_ptr_equal(offset, other.offset);
}

bool Expr::Deref::operator==(const Deref& other) const {
    return expr_ptr_equal(operand, other.operand);
}

bool Expr::Cast::operator==(const Cast& other) const {
    return target_type == other.target_type && expr_ptr_equal(operand, other.operand);
}

bool Expr::BitCast::operator==(const BitCast& other) const {
    return target_type == other.target_type && expr_ptr_equal(operand, other.operand);
}

bool Expr::BoxNew::operator==(const BoxNew& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(value, other.value);
}

bool Expr::BufAlloc::operator==(const BufAlloc& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(len, other.len) &&
           align_bytes == other.align_bytes;
}

bool Expr::ArenaCreate::operator==(const ArenaCreate& other) const {
    return expr_ptr_equal(cap, other.cap) && align_bytes == other.align_bytes;
}

bool Expr::ArenaAlloc::operator==(const ArenaAlloc& other) const {
    return var_name == other.var_name && elem_type == other.elem_type &&
           expr_ptr_equal(len, other.len) && align_bytes == other.align_bytes;
}

bool Expr::ArenaUsed::operator==(const ArenaUsed& other) const {
    return expr_ptr_equal(arena, other.arena);
}

bool Expr::ArenaCap::operator==(const ArenaCap& other) const {
    return expr_ptr_equal(arena, other.arena);
}

bool Expr::BufLen::operator==(const BufLen& other) const {
    return expr_ptr_equal(buf, other.buf);
}

bool Expr::MutexNew::operator==(const MutexNew& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(init, other.init);
}

bool Expr::AtomicNew::operator==(const AtomicNew& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(init, other.init);
}

bool Expr::AtomicLoad::operator==(const AtomicLoad& other) const {
    return expr_ptr_equal(target, other.target) && order == other.order;
}

bool Expr::AtomicFetchAdd::operator==(const AtomicFetchAdd& other) const {
    return expr_ptr_equal(target, other.target) && expr_ptr_equal(delta, other.delta) &&
           order == other.order;
}

bool Expr::AtomicCas::operator==(const AtomicCas& other) const {
    return expr_ptr_equal(target, other.target) && expr_ptr_equal(expected, other.expected) &&
           expr_ptr_equal(desired, other.desired) && success_order == other.success_order &&
           failure_order == other.failure_order;
}

bool Expr::Spawn::operator==(const Spawn& other) const {
    return callee_id == other.callee_id && args == other.args;
}

bool Expr::FnPtrIsNull::operator==(const FnPtrIsNull& other) const {
    return expr_ptr_equal(operand, other.operand);
}

bool Expr::CallIndirect::operator==(const CallIndirect& other) const {
    return expr_ptr_equal(callee, other.callee) && args == other.args;
}

bool Expr::CondVarWaitTimeout::operator==(const CondVarWaitTimeout& other) const {
    return expr_ptr_equal(condvar, other.condvar) && expr_ptr_equal(mutex, other.mutex) &&
           expr_ptr_equal(timeout_ns, other.timeout_ns);
}

bool Expr::RwLockNew::operator==(const RwLockNew& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(init, other.init);
}

bool Expr::ArcNew::operator==(const ArcNew& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(value, other.value);
}

bool Expr::ArcClone::operator==(const ArcClone& other) const {
    return expr_ptr_equal(arc, other.arc);
}

bool Expr::ArcDeref::operator==(const ArcDeref& other) const {
    return expr_ptr_equal(arc, other.arc);
}

bool Expr::ArcStrongCount::operator==(const ArcStrongCount& other) const {
    return expr_ptr_equal(arc, other.arc);
}

bool Expr::VecLen::operator==(const VecLen& other) const { return expr_ptr_equal(vec, other.vec); }
bool Expr::VecCap::operator==(const VecCap& other) const { return expr_ptr_equal(vec, other.vec); }
bool Expr::VecPush::operator==(const VecPush& other) const {
    return expr_ptr_equal(vec, other.vec) && expr_ptr_equal(value, other.value);
}
bool Expr::VecPop::operator==(const VecPop& other) const { return expr_ptr_equal(vec, other.vec); }
bool Expr::VecGet::operator==(const VecGet& other) const {
    return expr_ptr_equal(vec, other.vec) && expr_ptr_equal(index, other.index);
}
bool Expr::VecBorrow::operator==(const VecBorrow& other) const {
    return expr_ptr_equal(vec, other.vec) && expr_ptr_equal(index, other.index);
}
bool Expr::VecBorrowMut::operator==(const VecBorrowMut& other) const {
    return expr_ptr_equal(vec, other.vec) && expr_ptr_equal(index, other.index);
}
bool Expr::VecRemove::operator==(const VecRemove& other) const {
    return expr_ptr_equal(vec, other.vec) && expr_ptr_equal(index, other.index);
}
bool Expr::VecAsSlice::operator==(const VecAsSlice& other) const {
    return expr_ptr_equal(vec, other.vec);
}
bool Expr::VecAsMutSlice::operator==(const VecAsMutSlice& other) const {
    return expr_ptr_equal(vec, other.vec);
}
bool Expr::ArcNewWithDrop::operator==(const ArcNewWithDrop& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(value, other.value) &&
           expr_ptr_equal(drop_fn, other.drop_fn);
}
bool Expr::ArcIntoRaw::operator==(const ArcIntoRaw& other) const {
    return tag == other.tag && expr_ptr_equal(arc, other.arc);
}
bool Expr::ArcFromRaw::operator==(const ArcFromRaw& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(raw, other.raw);
}
bool Expr::ArcBorrowRaw::operator==(const ArcBorrowRaw& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(raw, other.raw);
}
bool Expr::ArcCloneRaw::operator==(const ArcCloneRaw& other) const {
    return elem_type == other.elem_type && expr_ptr_equal(raw, other.raw);
}
bool Expr::AtomicFetchSub::operator==(const AtomicFetchSub& other) const {
    return order == other.order && expr_ptr_equal(target, other.target) &&
           expr_ptr_equal(delta, other.delta);
}
bool Expr::AtomicSwap::operator==(const AtomicSwap& other) const {
    return order == other.order && expr_ptr_equal(target, other.target) &&
           expr_ptr_equal(value, other.value);
}
bool Expr::HandleIsNull::operator==(const HandleIsNull& other) const {
    return expr_ptr_equal(operand, other.operand);
}
bool Expr::RawPtrAsSlice::operator==(const RawPtrAsSlice& other) const {
    return expr_ptr_equal(ptr, other.ptr) && expr_ptr_equal(len, other.len);
}
bool Expr::RawPtrAsMutSlice::operator==(const RawPtrAsMutSlice& other) const {
    return expr_ptr_equal(ptr, other.ptr) && expr_ptr_equal(len, other.len);
}
bool Expr::SliceAsRawPtr::operator==(const SliceAsRawPtr& other) const {
    return expr_ptr_equal(slice, other.slice);
}
bool Expr::AlignedAllocBytes::operator==(const AlignedAllocBytes& other) const {
    return expr_ptr_equal(align, other.align) && expr_ptr_equal(size, other.size);
}
bool Expr::StrzAsSlice::operator==(const StrzAsSlice& other) const {
    return expr_ptr_equal(operand, other.operand);
}
bool Expr::SliceCmp::operator==(const SliceCmp& other) const {
    return expr_ptr_equal(a, other.a) && expr_ptr_equal(b, other.b);
}
bool Expr::SliceEq::operator==(const SliceEq& other) const {
    return expr_ptr_equal(a, other.a) && expr_ptr_equal(b, other.b);
}
bool Expr::SliceFindByte::operator==(const SliceFindByte& other) const {
    return expr_ptr_equal(slice, other.slice) && expr_ptr_equal(needle, other.needle);
}
bool Expr::VecReserve::operator==(const VecReserve& other) const {
    return expr_ptr_equal(vec, other.vec) && expr_ptr_equal(additional, other.additional);
}
bool Expr::VecExtendSlice::operator==(const VecExtendSlice& other) const {
    return expr_ptr_equal(vec, other.vec) && expr_ptr_equal(src, other.src);
}
bool Expr::SliceLoadBe::operator==(const SliceLoadBe& other) const {
    return target_type == other.target_type && expr_ptr_equal(slice, other.slice) &&
           expr_ptr_equal(offset, other.offset);
}
bool Expr::SliceLoadU16::operator==(const SliceLoadU16& other) const {
    return big_endian == other.big_endian && expr_ptr_equal(slice, other.slice) &&
           expr_ptr_equal(offset, other.offset);
}
bool Expr::RawPtrOffset::operator==(const RawPtrOffset& other) const {
    return expr_ptr_equal(ptr, other.ptr) && expr_ptr_equal(byte_offset, other.byte_offset);
}
bool Expr::RawPtrLoadPtr::operator==(const RawPtrLoadPtr& other) const {
    return expr_ptr_equal(ptr, other.ptr);
}
bool Expr::RawPtrLoadScalar::operator==(const RawPtrLoadScalar& other) const {
    return value_type == other.value_type && expr_ptr_equal(ptr, other.ptr);
}

Expr::Expr() = default;
Expr::Expr(LitBool v) : node(std::move(v)) {}
Expr::Expr(LitI32 v) : node(std::move(v)) {}
Expr::Expr(LitI64 v) : node(std::move(v)) {}
Expr::Expr(LitStrZ v) : node(std::move(v)) {}
Expr::Expr(Var v) : node(std::move(v)) {}
Expr::Expr(Unary v) : node(std::move(v)) {}
Expr::Expr(Binary v) : node(std::move(v)) {}
Expr::Expr(Call v) : node(std::move(v)) {}
Expr::Expr(StructInit v) : node(std::move(v)) {}
Expr::Expr(FieldGet v) : node(std::move(v)) {}
Expr::Expr(EnumInit v) : node(std::move(v)) {}
Expr::Expr(OkExpr v) : node(std::move(v)) {}
Expr::Expr(ErrExpr v) : node(std::move(v)) {}
Expr::Expr(SliceLen v) : node(std::move(v)) {}
Expr::Expr(SliceIndex v) : node(std::move(v)) {}
Expr::Expr(SubSlice v) : node(std::move(v)) {}
Expr::Expr(SliceLoadLe v) : node(std::move(v)) {}
Expr::Expr(Borrow v) : node(std::move(v)) {}
Expr::Expr(BorrowMut v) : node(std::move(v)) {}
Expr::Expr(Deref v) : node(std::move(v)) {}
Expr::Expr(LitU32 v) : node(std::move(v)) {}
Expr::Expr(LitU64 v) : node(std::move(v)) {}
Expr::Expr(LitF32 v) : node(std::move(v)) {}
Expr::Expr(LitF64 v) : node(std::move(v)) {}
Expr::Expr(Cast v) : node(std::move(v)) {}
Expr::Expr(BitCast v) : node(std::move(v)) {}
Expr::Expr(BoxNew v) : node(std::move(v)) {}
Expr::Expr(BufAlloc v) : node(std::move(v)) {}
Expr::Expr(StackBufZero v) : node(std::move(v)) {}
Expr::Expr(ArenaCreate v) : node(std::move(v)) {}
Expr::Expr(ArenaAlloc v) : node(std::move(v)) {}
Expr::Expr(ArenaUsed v) : node(std::move(v)) {}
Expr::Expr(ArenaCap v) : node(std::move(v)) {}
Expr::Expr(BufLen v) : node(std::move(v)) {}
Expr::Expr(BufAsSlice v) : node(std::move(v)) {}
Expr::Expr(BufAsMutSlice v) : node(std::move(v)) {}
Expr::Expr(MutexNew v) : node(std::move(v)) {}
Expr::Expr(AtomicNew v) : node(std::move(v)) {}
Expr::Expr(AtomicLoad v) : node(std::move(v)) {}
Expr::Expr(AtomicFetchAdd v) : node(std::move(v)) {}
Expr::Expr(AtomicCas v) : node(std::move(v)) {}
Expr::Expr(Spawn v) : node(std::move(v)) {}
Expr::Expr(Join v) : node(std::move(v)) {}
Expr::Expr(FnAddr v) : node(std::move(v)) {}
Expr::Expr(FnPtrNull v) : node(std::move(v)) {}
Expr::Expr(FnPtrIsNull v) : node(std::move(v)) {}
Expr::Expr(CallIndirect v) : node(std::move(v)) {}
Expr::Expr(CondVarNew v) : node(std::move(v)) {}
Expr::Expr(CondVarWaitTimeout v) : node(std::move(v)) {}
Expr::Expr(RwLockNew v) : node(std::move(v)) {}
Expr::Expr(ArcNew v) : node(std::move(v)) {}
Expr::Expr(ArcClone v) : node(std::move(v)) {}
Expr::Expr(ArcDeref v) : node(std::move(v)) {}
Expr::Expr(ArcStrongCount v) : node(std::move(v)) {}
Expr::Expr(ClockMonotonicNs v) : node(std::move(v)) {}
Expr::Expr(ClockRealtimeNs v) : node(std::move(v)) {}
Expr::Expr(VecNew v) : node(std::move(v)) {}
Expr::Expr(VecLen v) : node(std::move(v)) {}
Expr::Expr(VecCap v) : node(std::move(v)) {}
Expr::Expr(VecPush v) : node(std::move(v)) {}
Expr::Expr(VecPop v) : node(std::move(v)) {}
Expr::Expr(VecGet v) : node(std::move(v)) {}
Expr::Expr(VecBorrow v) : node(std::move(v)) {}
Expr::Expr(VecBorrowMut v) : node(std::move(v)) {}
Expr::Expr(VecRemove v) : node(std::move(v)) {}
Expr::Expr(VecAsSlice v) : node(std::move(v)) {}
Expr::Expr(VecAsMutSlice v) : node(std::move(v)) {}
Expr::Expr(ArcNewWithDrop v) : node(std::move(v)) {}
Expr::Expr(ArcIntoRaw v) : node(std::move(v)) {}
Expr::Expr(ArcFromRaw v) : node(std::move(v)) {}
Expr::Expr(ArcBorrowRaw v) : node(std::move(v)) {}
Expr::Expr(ArcCloneRaw v) : node(std::move(v)) {}
Expr::Expr(AtomicFetchSub v) : node(std::move(v)) {}
Expr::Expr(AtomicSwap v) : node(std::move(v)) {}
Expr::Expr(HandleNull v) : node(std::move(v)) {}
Expr::Expr(HandleIsNull v) : node(std::move(v)) {}
Expr::Expr(RawPtrAsSlice v) : node(std::move(v)) {}
Expr::Expr(RawPtrAsMutSlice v) : node(std::move(v)) {}
Expr::Expr(SliceAsRawPtr v) : node(std::move(v)) {}
Expr::Expr(OsErrnoGet v) : node(std::move(v)) {}
Expr::Expr(CpuCount v) : node(std::move(v)) {}
Expr::Expr(AlignedAllocBytes v) : node(std::move(v)) {}
Expr::Expr(StrzAsSlice v) : node(std::move(v)) {}
Expr::Expr(SliceCmp v) : node(std::move(v)) {}
Expr::Expr(SliceEq v) : node(std::move(v)) {}
Expr::Expr(SliceFindByte v) : node(std::move(v)) {}
Expr::Expr(VecReserve v) : node(std::move(v)) {}
Expr::Expr(VecExtendSlice v) : node(std::move(v)) {}
Expr::Expr(SliceLoadBe v) : node(std::move(v)) {}
Expr::Expr(SliceLoadU16 v) : node(std::move(v)) {}
Expr::Expr(VarAddrMut v) : node(std::move(v)) {}
Expr::Expr(RawPtrOffset v) : node(std::move(v)) {}
Expr::Expr(RawPtrLoadPtr v) : node(std::move(v)) {}
Expr::Expr(RawPtrLoadScalar v) : node(std::move(v)) {}
Expr::Expr(SizeofType v) : node(std::move(v)) {}
Expr::Expr(Variant v) : node(std::move(v)) {}

Expr::Expr(const Expr& other) : node(clone_expr_variant(other.node)) {}

Expr& Expr::operator=(const Expr& other) {
    if (this != &other) {
        node = clone_expr_variant(other.node);
    }
    return *this;
}

Expr::Expr(Expr&& other) noexcept = default;
Expr& Expr::operator=(Expr&& other) noexcept = default;
Expr::~Expr() = default;

Expr Expr::clone() const {
    return Expr(clone_expr_variant(node));
}

bool Expr::operator==(const Expr& other) const {
    return node == other.node;
}

Expr Expr::make_bool(bool value) { return Expr(LitBool{value}); }
Expr Expr::make_i32(int32_t value) { return Expr(LitI32{value}); }
Expr Expr::make_i64(int64_t value) { return Expr(LitI64{value}); }
Expr Expr::make_str_z(std::string value) { return Expr(LitStrZ{std::move(value)}); }
Expr Expr::make_var(std::string name) { return Expr(Var{std::move(name)}); }

Expr Expr::make_unary(UnaryOp op, Expr operand) {
    return Expr(Unary{op, std::make_unique<Expr>(std::move(operand))});
}

Expr Expr::make_binary(BinaryOp op, Expr lhs, Expr rhs) {
    return Expr(Binary{
        op,
        std::make_unique<Expr>(std::move(lhs)),
        std::make_unique<Expr>(std::move(rhs)),
    });
}

Expr Expr::make_call(std::string callee_id,
                     std::vector<Expr> args,
                     std::vector<TelosType> type_args) {
    return Expr(Call{std::move(callee_id), std::move(args), std::move(type_args)});
}

Expr Expr::make_struct_init(std::string type_name,
                            std::vector<Expr> field_values,
                            std::vector<TelosType> type_args) {
    return Expr(StructInit{std::move(type_name), std::move(field_values), std::move(type_args)});
}

Expr Expr::make_field_get(Expr base, std::string field_name) {
    return Expr(FieldGet{std::make_unique<Expr>(std::move(base)), std::move(field_name)});
}

Expr Expr::make_enum_init(std::string enum_name,
                          std::string variant_name,
                          std::optional<Expr> payload) {
    return Expr(EnumInit{
        std::move(enum_name),
        std::move(variant_name),
        payload.has_value() ? std::make_unique<Expr>(std::move(*payload)) : nullptr,
    });
}

Expr Expr::make_ok(TelosType ok_type, TelosType err_type, Expr value) {
    return Expr(OkExpr{
        std::move(ok_type),
        std::move(err_type),
        std::make_unique<Expr>(std::move(value)),
    });
}

Expr Expr::make_err(TelosType ok_type, TelosType err_type, Expr value) {
    return Expr(ErrExpr{
        std::move(ok_type),
        std::move(err_type),
        std::make_unique<Expr>(std::move(value)),
    });
}

Expr Expr::make_slice_len(Expr slice) {
    return Expr(SliceLen{std::make_unique<Expr>(std::move(slice))});
}

Expr Expr::make_slice_index(Expr slice, Expr index) {
    return Expr(SliceIndex{
        std::make_unique<Expr>(std::move(slice)),
        std::make_unique<Expr>(std::move(index)),
    });
}

Expr Expr::make_subslice(Expr slice, Expr start, Expr len) {
    return Expr(SubSlice{
        std::make_unique<Expr>(std::move(slice)),
        std::make_unique<Expr>(std::move(start)),
        std::make_unique<Expr>(std::move(len)),
    });
}

Expr Expr::make_slice_load_le(TelosType target_type, Expr slice, Expr offset) {
    return Expr(SliceLoadLe{
        std::move(target_type),
        std::make_unique<Expr>(std::move(slice)),
        std::make_unique<Expr>(std::move(offset)),
    });
}

Expr Expr::make_borrow(std::string var_name) {
    return Expr(Borrow{std::move(var_name)});
}

Expr Expr::make_borrow_mut(std::string var_name) {
    return Expr(BorrowMut{std::move(var_name)});
}

Expr Expr::make_deref(Expr operand) {
    return Expr(Deref{std::make_unique<Expr>(std::move(operand))});
}

Expr Expr::make_u32(uint32_t value) { return Expr(LitU32{value}); }
Expr Expr::make_u64(uint64_t value) { return Expr(LitU64{value}); }
Expr Expr::make_f32(float value) { return Expr(LitF32{value}); }
Expr Expr::make_f64(double value) { return Expr(LitF64{value}); }

Expr Expr::make_cast(TelosType target_type, Expr operand) {
    return Expr(Cast{std::move(target_type), std::make_unique<Expr>(std::move(operand))});
}

Expr Expr::make_bitcast(TelosType target_type, Expr operand) {
    return Expr(BitCast{std::move(target_type), std::make_unique<Expr>(std::move(operand))});
}

Expr Expr::make_box_new(TelosType elem_type, Expr value) {
    return Expr(BoxNew{std::move(elem_type), std::make_unique<Expr>(std::move(value))});
}

Expr Expr::make_buf_alloc(TelosType elem_type, Expr len, uint32_t align_bytes) {
    return Expr(BufAlloc{std::move(elem_type), std::make_unique<Expr>(std::move(len)), align_bytes});
}

Expr Expr::make_stack_buf_zero(TelosType elem_type, uint64_t len) {
    return Expr(StackBufZero{std::move(elem_type), len});
}

Expr Expr::make_arena_create(Expr cap, uint32_t align_bytes) {
    return Expr(ArenaCreate{std::make_unique<Expr>(std::move(cap)), align_bytes});
}

Expr Expr::make_arena_alloc(std::string var_name,
                            TelosType elem_type,
                            Expr len,
                            uint32_t align_bytes) {
    return Expr(ArenaAlloc{
        std::move(var_name), std::move(elem_type), std::make_unique<Expr>(std::move(len)),
        align_bytes});
}

Expr Expr::make_arena_used(Expr arena) {
    return Expr(ArenaUsed{std::make_unique<Expr>(std::move(arena))});
}

Expr Expr::make_arena_cap(Expr arena) {
    return Expr(ArenaCap{std::make_unique<Expr>(std::move(arena))});
}

Expr Expr::make_buf_len(Expr buf) {
    return Expr(BufLen{std::make_unique<Expr>(std::move(buf))});
}

Expr Expr::make_buf_as_slice(std::string var_name) {
    return Expr(BufAsSlice{std::move(var_name)});
}

Expr Expr::make_buf_as_mut_slice(std::string var_name) {
    return Expr(BufAsMutSlice{std::move(var_name)});
}

Expr Expr::make_mutex_new(TelosType elem_type, Expr init) {
    return Expr(MutexNew{std::move(elem_type), std::make_unique<Expr>(std::move(init))});
}

Expr Expr::make_atomic_new(TelosType elem_type, Expr init) {
    return Expr(AtomicNew{std::move(elem_type), std::make_unique<Expr>(std::move(init))});
}

Expr Expr::make_atomic_load(Expr target, MemoryOrder order) {
    return Expr(AtomicLoad{std::make_unique<Expr>(std::move(target)), order});
}

Expr Expr::make_atomic_fetch_add(Expr target, Expr delta, MemoryOrder order) {
    return Expr(AtomicFetchAdd{
        std::make_unique<Expr>(std::move(target)),
        std::make_unique<Expr>(std::move(delta)),
        order,
    });
}

Expr Expr::make_atomic_cas(Expr target,
                           Expr expected,
                           Expr desired,
                           MemoryOrder success_order,
                           MemoryOrder failure_order) {
    return Expr(AtomicCas{
        std::make_unique<Expr>(std::move(target)),
        std::make_unique<Expr>(std::move(expected)),
        std::make_unique<Expr>(std::move(desired)),
        success_order,
        failure_order,
    });
}

Expr Expr::make_spawn(std::string callee_id, std::vector<Expr> args) {
    return Expr(Spawn{std::move(callee_id), std::move(args)});
}

Expr Expr::make_join(std::string handle_var) {
    return Expr(Join{std::move(handle_var)});
}

Expr Expr::make_fn_addr(std::string callee_id) {
    return Expr(FnAddr{std::move(callee_id)});
}

Expr Expr::make_fn_ptr_null(TelosType fn_ptr_type) {
    return Expr(FnPtrNull{std::move(fn_ptr_type)});
}

Expr Expr::make_fn_ptr_is_null(Expr operand) {
    return Expr(FnPtrIsNull{std::make_unique<Expr>(std::move(operand))});
}

Expr Expr::make_call_indirect(Expr callee, std::vector<Expr> args) {
    return Expr(CallIndirect{std::make_unique<Expr>(std::move(callee)), std::move(args)});
}

Expr Expr::make_condvar_new() {
    return Expr(CondVarNew{});
}

Expr Expr::make_condvar_wait_timeout(Expr condvar, Expr mutex, Expr timeout_ns) {
    return Expr(CondVarWaitTimeout{
        std::make_unique<Expr>(std::move(condvar)),
        std::make_unique<Expr>(std::move(mutex)),
        std::make_unique<Expr>(std::move(timeout_ns)),
    });
}

Expr Expr::make_rwlock_new(TelosType elem_type, Expr init) {
    return Expr(RwLockNew{std::move(elem_type), std::make_unique<Expr>(std::move(init))});
}

Expr Expr::make_arc_new(TelosType elem_type, Expr value) {
    return Expr(ArcNew{std::move(elem_type), std::make_unique<Expr>(std::move(value))});
}

Expr Expr::make_arc_clone(Expr arc) {
    return Expr(ArcClone{std::make_unique<Expr>(std::move(arc))});
}

Expr Expr::make_arc_deref(Expr arc) {
    return Expr(ArcDeref{std::make_unique<Expr>(std::move(arc))});
}

Expr Expr::make_arc_strong_count(Expr arc) {
    return Expr(ArcStrongCount{std::make_unique<Expr>(std::move(arc))});
}

Expr Expr::make_clock_monotonic_ns() {
    return Expr(ClockMonotonicNs{});
}

Expr Expr::make_clock_realtime_ns() {
    return Expr(ClockRealtimeNs{});
}

Expr Expr::make_vec_new(TelosType elem_type) { return Expr(VecNew{std::move(elem_type)}); }
Expr Expr::make_vec_len(Expr vec) { return Expr(VecLen{std::make_unique<Expr>(std::move(vec))}); }
Expr Expr::make_vec_cap(Expr vec) { return Expr(VecCap{std::make_unique<Expr>(std::move(vec))}); }
Expr Expr::make_vec_push(Expr vec, Expr value) {
    return Expr(VecPush{std::make_unique<Expr>(std::move(vec)), std::make_unique<Expr>(std::move(value))});
}
Expr Expr::make_vec_pop(Expr vec) { return Expr(VecPop{std::make_unique<Expr>(std::move(vec))}); }
Expr Expr::make_vec_get(Expr vec, Expr index) {
    return Expr(VecGet{std::make_unique<Expr>(std::move(vec)), std::make_unique<Expr>(std::move(index))});
}
Expr Expr::make_vec_borrow(Expr vec, Expr index) {
    return Expr(VecBorrow{std::make_unique<Expr>(std::move(vec)), std::make_unique<Expr>(std::move(index))});
}
Expr Expr::make_vec_borrow_mut(Expr vec, Expr index) {
    return Expr(VecBorrowMut{std::make_unique<Expr>(std::move(vec)), std::make_unique<Expr>(std::move(index))});
}
Expr Expr::make_vec_remove(Expr vec, Expr index) {
    return Expr(VecRemove{std::make_unique<Expr>(std::move(vec)), std::make_unique<Expr>(std::move(index))});
}
Expr Expr::make_vec_as_slice(Expr vec) { return Expr(VecAsSlice{std::make_unique<Expr>(std::move(vec))}); }
Expr Expr::make_vec_as_mut_slice(Expr vec) { return Expr(VecAsMutSlice{std::make_unique<Expr>(std::move(vec))}); }
Expr Expr::make_arc_new_with_drop(TelosType elem_type, Expr value, Expr drop_fn) {
    return Expr(ArcNewWithDrop{
        std::move(elem_type),
        std::make_unique<Expr>(std::move(value)),
        std::make_unique<Expr>(std::move(drop_fn)),
    });
}
Expr Expr::make_arc_into_raw(Expr arc, std::string tag) {
    return Expr(ArcIntoRaw{std::make_unique<Expr>(std::move(arc)), std::move(tag)});
}
Expr Expr::make_arc_from_raw(TelosType elem_type, Expr raw) {
    return Expr(ArcFromRaw{std::move(elem_type), std::make_unique<Expr>(std::move(raw))});
}
Expr Expr::make_arc_borrow_raw(TelosType elem_type, Expr raw) {
    return Expr(ArcBorrowRaw{std::move(elem_type), std::make_unique<Expr>(std::move(raw))});
}
Expr Expr::make_arc_clone_raw(TelosType elem_type, Expr raw) {
    return Expr(ArcCloneRaw{std::move(elem_type), std::make_unique<Expr>(std::move(raw))});
}
Expr Expr::make_atomic_fetch_sub(Expr target, Expr delta, MemoryOrder order) {
    return Expr(AtomicFetchSub{std::make_unique<Expr>(std::move(target)),
                               std::make_unique<Expr>(std::move(delta)), order});
}
Expr Expr::make_atomic_swap(Expr target, Expr value, MemoryOrder order) {
    return Expr(AtomicSwap{std::make_unique<Expr>(std::move(target)),
                           std::make_unique<Expr>(std::move(value)), order});
}
Expr Expr::make_handle_null(std::string tag) { return Expr(HandleNull{std::move(tag)}); }
Expr Expr::make_handle_is_null(Expr operand) {
    return Expr(HandleIsNull{std::make_unique<Expr>(std::move(operand))});
}
Expr Expr::make_raw_ptr_as_slice(Expr ptr, Expr len) {
    return Expr(RawPtrAsSlice{std::make_unique<Expr>(std::move(ptr)),
                              std::make_unique<Expr>(std::move(len))});
}
Expr Expr::make_raw_ptr_as_mut_slice(Expr ptr, Expr len) {
    return Expr(RawPtrAsMutSlice{std::make_unique<Expr>(std::move(ptr)),
                                 std::make_unique<Expr>(std::move(len))});
}
Expr Expr::make_slice_as_raw_ptr(Expr slice) {
    return Expr(SliceAsRawPtr{std::make_unique<Expr>(std::move(slice))});
}
Expr Expr::make_os_errno_get() { return Expr(OsErrnoGet{}); }
Expr Expr::make_cpu_count() { return Expr(CpuCount{}); }
Expr Expr::make_aligned_alloc_bytes(Expr align, Expr size) {
    return Expr(AlignedAllocBytes{std::make_unique<Expr>(std::move(align)),
                                  std::make_unique<Expr>(std::move(size))});
}
Expr Expr::make_strz_as_slice(Expr operand) {
    return Expr(StrzAsSlice{std::make_unique<Expr>(std::move(operand))});
}
Expr Expr::make_slice_cmp(Expr a, Expr b) {
    return Expr(SliceCmp{std::make_unique<Expr>(std::move(a)),
                         std::make_unique<Expr>(std::move(b))});
}
Expr Expr::make_slice_eq(Expr a, Expr b) {
    return Expr(SliceEq{std::make_unique<Expr>(std::move(a)),
                        std::make_unique<Expr>(std::move(b))});
}
Expr Expr::make_slice_find_byte(Expr slice, Expr needle) {
    return Expr(SliceFindByte{std::make_unique<Expr>(std::move(slice)),
                              std::make_unique<Expr>(std::move(needle))});
}
Expr Expr::make_vec_reserve(Expr vec, Expr additional) {
    return Expr(VecReserve{std::make_unique<Expr>(std::move(vec)),
                           std::make_unique<Expr>(std::move(additional))});
}
Expr Expr::make_vec_extend_slice(Expr vec, Expr src) {
    return Expr(VecExtendSlice{std::make_unique<Expr>(std::move(vec)),
                               std::make_unique<Expr>(std::move(src))});
}
Expr Expr::make_slice_load_be(TelosType target_type, Expr slice, Expr offset) {
    return Expr(SliceLoadBe{std::move(target_type),
                            std::make_unique<Expr>(std::move(slice)),
                            std::make_unique<Expr>(std::move(offset))});
}
Expr Expr::make_slice_load_u16(bool big_endian, Expr slice, Expr offset) {
    return Expr(SliceLoadU16{big_endian,
                             std::make_unique<Expr>(std::move(slice)),
                             std::make_unique<Expr>(std::move(offset))});
}
Expr Expr::make_var_addr_mut(std::string var_name) {
    return Expr(VarAddrMut{std::move(var_name)});
}
Expr Expr::make_raw_ptr_offset(Expr ptr, Expr byte_offset) {
    return Expr(RawPtrOffset{std::make_unique<Expr>(std::move(ptr)),
                             std::make_unique<Expr>(std::move(byte_offset))});
}
Expr Expr::make_raw_ptr_load_ptr(Expr ptr) {
    return Expr(RawPtrLoadPtr{std::make_unique<Expr>(std::move(ptr))});
}
Expr Expr::make_raw_ptr_load_scalar(TelosType value_type, Expr ptr) {
    return Expr(RawPtrLoadScalar{std::move(value_type),
                                 std::make_unique<Expr>(std::move(ptr))});
}
Expr Expr::make_sizeof_type(TelosType target_type) {
    return Expr(SizeofType{std::move(target_type)});
}

// ============================================================================
// MatchArm & Stmt
// ============================================================================

MatchArm::MatchArm() = default;
MatchArm::MatchArm(std::string variant_name_,
                   std::optional<std::string> bind_name_,
                   std::vector<Stmt> body_)
    : variant_name(std::move(variant_name_)),
      bind_name(std::move(bind_name_)),
      body(std::move(body_)) {}
MatchArm::MatchArm(const MatchArm& other) = default;
MatchArm& MatchArm::operator=(const MatchArm& other) = default;
MatchArm::MatchArm(MatchArm&& other) noexcept = default;
MatchArm& MatchArm::operator=(MatchArm&& other) noexcept = default;
MatchArm::~MatchArm() = default;

bool MatchArm::operator==(const MatchArm& other) const {
    return variant_name == other.variant_name && bind_name == other.bind_name &&
           body == other.body;
}

bool Stmt::Let::operator==(const Let& other) const {
    return name == other.name && type == other.type && init == other.init;
}

bool Stmt::Assign::operator==(const Assign& other) const {
    return name == other.name && value == other.value;
}

bool Stmt::If::operator==(const If& other) const {
    return cond == other.cond && then_body == other.then_body && else_body == other.else_body;
}

bool Stmt::While::operator==(const While& other) const {
    return cond == other.cond && invariants == other.invariants &&
           decreases == other.decreases && body == other.body;
}

bool Stmt::Return::operator==(const Return& other) const {
    return value == other.value;
}

bool Stmt::ExprStmt::operator==(const ExprStmt& other) const {
    return expr == other.expr;
}

bool Stmt::FieldSet::operator==(const FieldSet& other) const {
    return var_name == other.var_name && field_name == other.field_name && value == other.value;
}

bool Stmt::DerefAssign::operator==(const DerefAssign& other) const {
    return var_name == other.var_name && value == other.value;
}

bool Stmt::Match::operator==(const Match& other) const {
    return scrutinee == other.scrutinee && arms == other.arms;
}

bool Stmt::SliceSet::operator==(const SliceSet& other) const {
    return var_name == other.var_name && index == other.index && value == other.value;
}

bool Stmt::SliceCopy::operator==(const SliceCopy& other) const {
    return dst == other.dst && dst_ofs == other.dst_ofs && src == other.src &&
           src_ofs == other.src_ofs && len == other.len;
}

bool Stmt::SliceStoreLe::operator==(const SliceStoreLe& other) const {
    return value_type == other.value_type && var_name == other.var_name &&
           offset == other.offset && value == other.value;
}

bool Stmt::AtomicStore::operator==(const AtomicStore& other) const {
    return target == other.target && value == other.value && order == other.order;
}

bool Stmt::WithLock::operator==(const WithLock& other) const {
    return mutex_expr == other.mutex_expr && guard_name == other.guard_name && body == other.body;
}

bool Stmt::CondVarWait::operator==(const CondVarWait& other) const {
    return condvar == other.condvar && mutex == other.mutex;
}

bool Stmt::CondVarNotify::operator==(const CondVarNotify& other) const {
    return condvar == other.condvar && all == other.all;
}

bool Stmt::WithReadLock::operator==(const WithReadLock& other) const {
    return rwlock_expr == other.rwlock_expr && guard_name == other.guard_name && body == other.body;
}

bool Stmt::WithWriteLock::operator==(const WithWriteLock& other) const {
    return rwlock_expr == other.rwlock_expr && guard_name == other.guard_name && body == other.body;
}

bool Stmt::VecSet::operator==(const VecSet& other) const {
    return vec == other.vec && index == other.index && value == other.value;
}

bool Stmt::VecClear::operator==(const VecClear& other) const {
    return vec == other.vec;
}

bool Stmt::OsErrnoSet::operator==(const OsErrnoSet& other) const {
    return value == other.value;
}

bool Stmt::AlignedFreeBytes::operator==(const AlignedFreeBytes& other) const {
    return ptr == other.ptr;
}

bool Stmt::SliceFill::operator==(const SliceFill& other) const {
    return dst == other.dst && value == other.value;
}

bool Stmt::VecTruncate::operator==(const VecTruncate& other) const {
    return vec == other.vec && new_len == other.new_len;
}

bool Stmt::SliceStoreBe::operator==(const SliceStoreBe& other) const {
    return value_type == other.value_type && var_name == other.var_name &&
           offset == other.offset && value == other.value;
}

bool Stmt::SliceStoreU16::operator==(const SliceStoreU16& other) const {
    return big_endian == other.big_endian && var_name == other.var_name &&
           offset == other.offset && value == other.value;
}

bool Stmt::ThreadSleepNs::operator==(const ThreadSleepNs& other) const {
    return ns == other.ns;
}

bool Stmt::RawPtrStorePtr::operator==(const RawPtrStorePtr& other) const {
    return ptr == other.ptr && value == other.value;
}

bool Stmt::RawPtrStoreScalar::operator==(const RawPtrStoreScalar& other) const {
    return value_type == other.value_type && ptr == other.ptr && value == other.value;
}

Stmt::Stmt() = default;
Stmt::Stmt(Let v) : node(std::move(v)) {}
Stmt::Stmt(Assign v) : node(std::move(v)) {}
Stmt::Stmt(If v) : node(std::move(v)) {}
Stmt::Stmt(While v) : node(std::move(v)) {}
Stmt::Stmt(Return v) : node(std::move(v)) {}
Stmt::Stmt(ExprStmt v) : node(std::move(v)) {}
Stmt::Stmt(FieldSet v) : node(std::move(v)) {}
Stmt::Stmt(DerefAssign v) : node(std::move(v)) {}
Stmt::Stmt(Match v) : node(std::move(v)) {}
Stmt::Stmt(SliceSet v) : node(std::move(v)) {}
Stmt::Stmt(SliceCopy v) : node(std::move(v)) {}
Stmt::Stmt(SliceStoreLe v) : node(std::move(v)) {}
Stmt::Stmt(AtomicStore v) : node(std::move(v)) {}
Stmt::Stmt(WithLock v) : node(std::move(v)) {}
Stmt::Stmt(ArenaReset v) : node(std::move(v)) {}
Stmt::Stmt(CondVarWait v) : node(std::move(v)) {}
Stmt::Stmt(CondVarNotify v) : node(std::move(v)) {}
Stmt::Stmt(WithReadLock v) : node(std::move(v)) {}
Stmt::Stmt(WithWriteLock v) : node(std::move(v)) {}
Stmt::Stmt(VecSet v) : node(std::move(v)) {}
Stmt::Stmt(VecClear v) : node(std::move(v)) {}
Stmt::Stmt(OsErrnoSet v) : node(std::move(v)) {}
Stmt::Stmt(ThreadYield v) : node(std::move(v)) {}
Stmt::Stmt(AlignedFreeBytes v) : node(std::move(v)) {}
Stmt::Stmt(SliceFill v) : node(std::move(v)) {}
Stmt::Stmt(VecTruncate v) : node(std::move(v)) {}
Stmt::Stmt(SliceStoreBe v) : node(std::move(v)) {}
Stmt::Stmt(SliceStoreU16 v) : node(std::move(v)) {}
Stmt::Stmt(ThreadSleepNs v) : node(std::move(v)) {}
Stmt::Stmt(RawPtrStorePtr v) : node(std::move(v)) {}
Stmt::Stmt(RawPtrStoreScalar v) : node(std::move(v)) {}
Stmt::Stmt(Variant v) : node(std::move(v)) {}

Stmt::Stmt(const Stmt& other) : node(clone_stmt_variant(other.node)) {}

Stmt& Stmt::operator=(const Stmt& other) {
    if (this != &other) {
        node = clone_stmt_variant(other.node);
    }
    return *this;
}

Stmt::Stmt(Stmt&& other) noexcept = default;
Stmt& Stmt::operator=(Stmt&& other) noexcept = default;
Stmt::~Stmt() = default;

Stmt Stmt::clone() const {
    return Stmt(clone_stmt_variant(node));
}

bool Stmt::operator==(const Stmt& other) const {
    return node == other.node;
}

Stmt Stmt::make_while(Expr cond,
                      std::vector<Expr> invariants,
                      std::optional<Expr> decreases,
                      std::vector<Stmt> body) {
    return Stmt(While{
        std::move(cond),
        std::move(invariants),
        std::move(decreases),
        std::move(body),
    });
}

Stmt Stmt::make_field_set(std::string var_name, std::string field_name, Expr value) {
    return Stmt(FieldSet{std::move(var_name), std::move(field_name), std::move(value)});
}

Stmt Stmt::make_deref_assign(std::string var_name, Expr value) {
    return Stmt(DerefAssign{std::move(var_name), std::move(value)});
}

Stmt Stmt::make_match(Expr scrutinee, std::vector<MatchArm> arms) {
    return Stmt(Match{std::move(scrutinee), std::move(arms)});
}

Stmt Stmt::make_slice_set(std::string var_name, Expr index, Expr value) {
    return Stmt(SliceSet{std::move(var_name), std::move(index), std::move(value)});
}

Stmt Stmt::make_slice_copy(Expr dst, Expr dst_ofs, Expr src, Expr src_ofs, Expr len) {
    return Stmt(SliceCopy{
        std::move(dst),
        std::move(dst_ofs),
        std::move(src),
        std::move(src_ofs),
        std::move(len),
    });
}

Stmt Stmt::make_slice_store_le(TelosType value_type,
                               std::string var_name,
                               Expr offset,
                               Expr value) {
    return Stmt(SliceStoreLe{
        std::move(value_type),
        std::move(var_name),
        std::move(offset),
        std::move(value),
    });
}

Stmt Stmt::make_atomic_store(Expr target, Expr value, MemoryOrder order) {
    return Stmt(AtomicStore{std::move(target), std::move(value), order});
}

Stmt Stmt::make_with_lock(Expr mutex_expr, std::string guard_name, std::vector<Stmt> body) {
    return Stmt(WithLock{std::move(mutex_expr), std::move(guard_name), std::move(body)});
}

Stmt Stmt::make_arena_reset(std::string var_name) {
    return Stmt(ArenaReset{std::move(var_name)});
}

Stmt Stmt::make_condvar_wait(Expr condvar, Expr mutex) {
    return Stmt(CondVarWait{std::move(condvar), std::move(mutex)});
}

Stmt Stmt::make_condvar_notify(Expr condvar, bool all) {
    return Stmt(CondVarNotify{std::move(condvar), all});
}

Stmt Stmt::make_with_read_lock(Expr rwlock_expr, std::string guard_name, std::vector<Stmt> body) {
    return Stmt(WithReadLock{std::move(rwlock_expr), std::move(guard_name), std::move(body)});
}

Stmt Stmt::make_with_write_lock(Expr rwlock_expr, std::string guard_name, std::vector<Stmt> body) {
    return Stmt(WithWriteLock{std::move(rwlock_expr), std::move(guard_name), std::move(body)});
}

Stmt Stmt::make_vec_set(Expr vec, Expr index, Expr value) {
    return Stmt(VecSet{std::move(vec), std::move(index), std::move(value)});
}

Stmt Stmt::make_vec_clear(Expr vec) {
    return Stmt(VecClear{std::move(vec)});
}

Stmt Stmt::make_os_errno_set(Expr value) {
    return Stmt(OsErrnoSet{std::move(value)});
}

Stmt Stmt::make_thread_yield() {
    return Stmt(ThreadYield{});
}

Stmt Stmt::make_aligned_free_bytes(Expr ptr) {
    return Stmt(AlignedFreeBytes{std::move(ptr)});
}

Stmt Stmt::make_slice_fill(Expr dst, Expr value) {
    return Stmt(SliceFill{std::move(dst), std::move(value)});
}

Stmt Stmt::make_vec_truncate(Expr vec, Expr new_len) {
    return Stmt(VecTruncate{std::move(vec), std::move(new_len)});
}

Stmt Stmt::make_slice_store_be(TelosType value_type,
                               std::string var_name,
                               Expr offset,
                               Expr value) {
    return Stmt(SliceStoreBe{std::move(value_type), std::move(var_name),
                             std::move(offset), std::move(value)});
}

Stmt Stmt::make_slice_store_u16(bool big_endian,
                                std::string var_name,
                                Expr offset,
                                Expr value) {
    return Stmt(SliceStoreU16{big_endian, std::move(var_name),
                              std::move(offset), std::move(value)});
}

Stmt Stmt::make_thread_sleep_ns(Expr ns) {
    return Stmt(ThreadSleepNs{std::move(ns)});
}

Stmt Stmt::make_raw_ptr_store_ptr(Expr ptr, Expr value) {
    return Stmt(RawPtrStorePtr{std::move(ptr), std::move(value)});
}

Stmt Stmt::make_raw_ptr_store_scalar(TelosType value_type, Expr ptr, Expr value) {
    return Stmt(RawPtrStoreScalar{std::move(value_type), std::move(ptr), std::move(value)});
}

// ============================================================================
// Conversion Helpers
// ============================================================================

std::string_view primitive_type_to_string(TypeKind k) noexcept {
    switch (k) {
        case TypeKind::Void:         return "void";
        case TypeKind::Bool:         return "bool";
        case TypeKind::I32:          return "i32";
        case TypeKind::I64:          return "i64";
        case TypeKind::U8:           return "u8";
        case TypeKind::StrZ:         return "str_z";
        case TypeKind::Struct:       return "struct";
        case TypeKind::Enum:         return "enum";
        case TypeKind::Result:       return "result";
        case TypeKind::Slice:        return "slice";
        case TypeKind::Own:          return "own";
        case TypeKind::Ref:          return "ref";
        case TypeKind::MutRef:       return "mut_ref";
        case TypeKind::Handle:       return "handle";
        case TypeKind::U32:          return "u32";
        case TypeKind::U64:          return "u64";
        case TypeKind::F32:          return "f32";
        case TypeKind::F64:          return "f64";
        case TypeKind::MutSlice:     return "mut_slice";
        case TypeKind::Box:          return "box";
        case TypeKind::Buf:          return "buf";
        case TypeKind::Mutex:        return "mutex";
        case TypeKind::Atomic:       return "atomic";
        case TypeKind::ThreadHandle: return "thread_handle";
        case TypeKind::TypeParam:    return "type_param";
        case TypeKind::TypeApp:      return "type_app";
        case TypeKind::StackBuf:     return "stack_buf";
        case TypeKind::Arena:        return "arena";
        case TypeKind::FnPtr:        return "fn_ptr";
        case TypeKind::CondVar:      return "condvar";
        case TypeKind::RwLock:       return "rwlock";
        case TypeKind::Arc:          return "arc";
        case TypeKind::Vec:          return "vec";
    }
    return "void";
}

std::string type_to_string(const TelosType& t) {
    switch (t.kind) {
        case TypeKind::Void:   return "void";
        case TypeKind::Bool:   return "bool";
        case TypeKind::I32:    return "i32";
        case TypeKind::I64:    return "i64";
        case TypeKind::U8:     return "u8";
        case TypeKind::StrZ:   return "str_z";
        case TypeKind::U32:    return "u32";
        case TypeKind::U64:    return "u64";
        case TypeKind::F32:    return "f32";
        case TypeKind::F64:    return "f64";
        case TypeKind::Struct:
            return t.name.empty() ? "struct" : ("struct:" + t.name);
        case TypeKind::Enum:
            return t.name.empty() ? "enum" : ("enum:" + t.name);
        case TypeKind::Result:
            if (!t.elem || !t.err_type) {
                return "result";
            }
            return "result<" + type_to_string(*t.elem) + "," + type_to_string(*t.err_type) + ">";
        case TypeKind::Slice:
            return t.elem ? ("slice<" + type_to_string(*t.elem) + ">") : "slice";
        case TypeKind::Own:
            return t.elem ? ("own<" + type_to_string(*t.elem) + ">") : "own";
        case TypeKind::Ref:
            return t.elem ? ("ref<" + type_to_string(*t.elem) + ">") : "ref";
        case TypeKind::MutRef:
            return t.elem ? ("mut_ref<" + type_to_string(*t.elem) + ">") : "mut_ref";
        case TypeKind::Handle:
            if (t.is_linear) {
                return t.name.empty() ? "linear_handle" : ("linear_handle<" + t.name + ">");
            }
            return t.name.empty() ? "handle" : ("handle<" + t.name + ">");
        case TypeKind::MutSlice:
            return t.elem ? ("mut_slice<" + type_to_string(*t.elem) + ">") : "mut_slice";
        case TypeKind::Box:
            return t.elem ? ("box<" + type_to_string(*t.elem) + ">") : "box";
        case TypeKind::Buf:
            return t.elem ? ("buf<" + type_to_string(*t.elem) + ">") : "buf";
        case TypeKind::StackBuf:
            return t.elem ? ("stack_buf<" + type_to_string(*t.elem) + "," +
                             std::to_string(t.array_len) + ">")
                          : "stack_buf";
        case TypeKind::Arena:
            return "arena";
        case TypeKind::CondVar:
            return "condvar";
        case TypeKind::RwLock:
            return t.elem ? ("rwlock<" + type_to_string(*t.elem) + ">") : "rwlock";
        case TypeKind::Arc:
            return t.elem ? ("arc<" + type_to_string(*t.elem) + ">") : "arc";
        case TypeKind::Vec:
            return t.elem ? ("vec<" + type_to_string(*t.elem) + ">") : "vec";
        case TypeKind::FnPtr: {
            std::string out = "fn_ptr<(";
            for (size_t i = 0; i < t.fn_params.size(); ++i) {
                if (i > 0) out.push_back(',');
                out.append(type_to_string(t.fn_params[i]));
            }
            out.append(")->");
            out.append(t.elem ? type_to_string(*t.elem) : "void");
            if (t.fn_effects != EffectBits::Pure) {
                out.append(";effects=");
                const auto names = effects_to_names(t.fn_effects);
                for (size_t i = 0; i < names.size(); ++i) {
                    if (i > 0) out.push_back('|');
                    out.append(names[i]);
                }
            }
            out.push_back('>');
            return out;
        }
        case TypeKind::Mutex:
            return t.elem ? ("mutex<" + type_to_string(*t.elem) + ">") : "mutex";
        case TypeKind::Atomic:
            return t.elem ? ("atomic<" + type_to_string(*t.elem) + ">") : "atomic";
        case TypeKind::ThreadHandle:
            return t.elem ? ("thread_handle<" + type_to_string(*t.elem) + ">") : "thread_handle";
        case TypeKind::TypeParam:
            return t.name.empty() ? "type_param" : ("type_param:" + t.name);
        case TypeKind::TypeApp: {
            if (t.name.empty()) {
                return "type_app";
            }
            std::string out = "type_app:" + t.name + "<";
            for (size_t i = 0; i < t.type_args.size(); ++i) {
                if (i > 0) out.push_back(',');
                out.append(type_to_string(t.type_args[i]));
            }
            out.push_back('>');
            return out;
        }
    }
    return "void";
}

std::optional<TelosType> string_to_type(std::string_view s) noexcept {
    try {
        return parse_type_string_impl(s, 0);
    } catch (...) {
        return std::nullopt;
    }
}

std::string_view taint_role_to_string(TaintRole role) noexcept {
    switch (role) {
        case TaintRole::None:      return "none";
        case TaintRole::Source:    return "source";
        case TaintRole::Sink:      return "sink";
        case TaintRole::Sanitizer: return "sanitizer";
    }
    return "none";
}

std::optional<TaintRole> string_to_taint_role(std::string_view s) noexcept {
    if (s == "none")      return TaintRole::None;
    if (s == "source")    return TaintRole::Source;
    if (s == "sink")      return TaintRole::Sink;
    if (s == "sanitizer") return TaintRole::Sanitizer;
    return std::nullopt;
}

std::string_view typestate_op_to_string(TypestateOp op) noexcept {
    switch (op) {
        case TypestateOp::None:  return "none";
        case TypestateOp::Open:  return "open";
        case TypestateOp::Use:   return "use";
        case TypestateOp::Close: return "close";
    }
    return "none";
}

std::optional<TypestateOp> string_to_typestate_op(std::string_view s) noexcept {
    if (s == "none")  return TypestateOp::None;
    if (s == "open")  return TypestateOp::Open;
    if (s == "use")   return TypestateOp::Use;
    if (s == "close") return TypestateOp::Close;
    return std::nullopt;
}

std::string_view memory_order_to_string(MemoryOrder order) noexcept {
    switch (order) {
        case MemoryOrder::Relaxed: return "relaxed";
        case MemoryOrder::Acquire: return "acquire";
        case MemoryOrder::Release: return "release";
        case MemoryOrder::AcqRel:  return "acq_rel";
        case MemoryOrder::SeqCst:  return "seq_cst";
    }
    return "seq_cst";
}

std::optional<MemoryOrder> string_to_memory_order(std::string_view s) noexcept {
    if (s == "relaxed") return MemoryOrder::Relaxed;
    if (s == "acquire") return MemoryOrder::Acquire;
    if (s == "release") return MemoryOrder::Release;
    if (s == "acq_rel") return MemoryOrder::AcqRel;
    if (s == "seq_cst") return MemoryOrder::SeqCst;
    return std::nullopt;
}

std::string_view visibility_to_string(Visibility vis) noexcept {
    switch (vis) {
        case Visibility::Private: return "private";
        case Visibility::Public:  return "public";
    }
    return "private";
}

std::optional<Visibility> string_to_visibility(std::string_view s) noexcept {
    if (s == "private") return Visibility::Private;
    if (s == "public")  return Visibility::Public;
    return std::nullopt;
}

std::optional<QualifiedName> split_qualified_name(std::string_view s) noexcept {
    const size_t sep = s.find("::");
    if (sep == std::string_view::npos) {
        return std::nullopt;
    }
    const std::string_view alias = s.substr(0, sep);
    const std::string_view local = s.substr(sep + 2);
    if (alias.empty() || local.empty() || local.front() == ':') {
        return std::nullopt;
    }
    if (local.find("::") != std::string_view::npos) {
        return std::nullopt;
    }
    if (alias.find(':') != std::string_view::npos) {
        return std::nullopt;
    }
    return QualifiedName{alias, local};
}

std::vector<std::string> effects_to_names(uint32_t effects) {
    // Canonical alphabetical ordering matches spec ("ffi", "io", ...).
    std::vector<std::string> out;
    if ((effects & EffectBits::Alloc) != 0)    out.emplace_back("alloc");
    if ((effects & EffectBits::Ffi) != 0)      out.emplace_back("ffi");
    if ((effects & EffectBits::Io) != 0)       out.emplace_back("io");
    if ((effects & EffectBits::Lock) != 0)     out.emplace_back("lock");
    if ((effects & EffectBits::ReadMem) != 0)  out.emplace_back("read_mem");
    if ((effects & EffectBits::Thread) != 0)   out.emplace_back("thread");
    if ((effects & EffectBits::WriteMem) != 0) out.emplace_back("write_mem");
    return out;
}

std::optional<uint32_t> name_to_effect_bit(std::string_view name) noexcept {
    if (name == "pure")      return EffectBits::Pure;
    if (name == "read_mem")  return EffectBits::ReadMem;
    if (name == "write_mem") return EffectBits::WriteMem;
    if (name == "alloc")     return EffectBits::Alloc;
    if (name == "lock")      return EffectBits::Lock;
    if (name == "io")        return EffectBits::Io;
    if (name == "ffi")       return EffectBits::Ffi;
    if (name == "thread")    return EffectBits::Thread;
    return std::nullopt;
}

std::optional<uint32_t> names_to_effects(std::span<const std::string_view> names) noexcept {
    uint32_t mask = EffectBits::Pure;
    for (std::string_view n : names) {
        const auto bit = name_to_effect_bit(n);
        if (!bit.has_value()) {
            return std::nullopt;
        }
        mask |= *bit;
    }
    return mask;
}

std::string_view unary_op_to_string(UnaryOp op) noexcept {
    switch (op) {
        case UnaryOp::Neg:       return "neg";
        case UnaryOp::Not:       return "not";
        case UnaryOp::BitNot:    return "bit_not";
        case UnaryOp::BitCtz:    return "bit_ctz";
        case UnaryOp::BitClz:    return "bit_clz";
        case UnaryOp::BitPopcnt: return "bit_popcnt";
        case UnaryOp::BitBswap:  return "bit_bswap";
    }
    return "neg";
}

std::optional<UnaryOp> string_to_unary_op(std::string_view s) noexcept {
    if (s == "neg")        return UnaryOp::Neg;
    if (s == "not")        return UnaryOp::Not;
    if (s == "bit_not")    return UnaryOp::BitNot;
    if (s == "bit_ctz")    return UnaryOp::BitCtz;
    if (s == "bit_clz")    return UnaryOp::BitClz;
    if (s == "bit_popcnt") return UnaryOp::BitPopcnt;
    if (s == "bit_bswap")  return UnaryOp::BitBswap;
    return std::nullopt;
}

std::string_view binary_op_to_string(BinaryOp op) noexcept {
    switch (op) {
        case BinaryOp::Add:    return "add";
        case BinaryOp::Sub:    return "sub";
        case BinaryOp::Mul:    return "mul";
        case BinaryOp::Div:    return "div";
        case BinaryOp::Rem:    return "rem";
        case BinaryOp::BitAnd: return "bit_and";
        case BinaryOp::BitOr:  return "bit_or";
        case BinaryOp::BitXor: return "bit_xor";
        case BinaryOp::Shl:    return "shl";
        case BinaryOp::Shr:    return "shr";
        case BinaryOp::Eq:     return "eq";
        case BinaryOp::Neq:    return "neq";
        case BinaryOp::Lt:     return "lt";
        case BinaryOp::Lte:    return "lte";
        case BinaryOp::Gt:     return "gt";
        case BinaryOp::Gte:    return "gte";
        case BinaryOp::And:    return "and";
        case BinaryOp::Or:     return "or";
    }
    return "add";
}

std::optional<BinaryOp> string_to_binary_op(std::string_view s) noexcept {
    if (s == "add")     return BinaryOp::Add;
    if (s == "sub")     return BinaryOp::Sub;
    if (s == "mul")     return BinaryOp::Mul;
    if (s == "div")     return BinaryOp::Div;
    if (s == "rem")     return BinaryOp::Rem;
    if (s == "bit_and") return BinaryOp::BitAnd;
    if (s == "bit_or")  return BinaryOp::BitOr;
    if (s == "bit_xor") return BinaryOp::BitXor;
    if (s == "shl")     return BinaryOp::Shl;
    if (s == "shr")     return BinaryOp::Shr;
    if (s == "eq")      return BinaryOp::Eq;
    if (s == "neq")     return BinaryOp::Neq;
    if (s == "lt")      return BinaryOp::Lt;
    if (s == "lte")     return BinaryOp::Lte;
    if (s == "gt")      return BinaryOp::Gt;
    if (s == "gte")     return BinaryOp::Gte;
    if (s == "and")     return BinaryOp::And;
    if (s == "or")      return BinaryOp::Or;
    return std::nullopt;
}

bool uses_v2_features(const TelosModule& mod) noexcept {
    if (!mod.tests.empty()) {
        return true;
    }
    for (const auto& ext : mod.externs) {
        if (!ext.requires_exprs.empty() || !ext.ensures_exprs.empty()) {
            return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (stmts_contain_while(fn.body)) {
            return true;
        }
    }
    return false;
}

bool uses_v3_features(const TelosModule& mod) noexcept {
    if (!mod.structs.empty() || !mod.enums.empty()) {
        return true;
    }
    for (const auto& ext : mod.externs) {
        if (ext.taint_role != TaintRole::None || ext.typestate_op != TypestateOp::None) {
            return true;
        }
        if (is_v3_type(ext.ret_type)) {
            return true;
        }
        for (const auto& p : ext.params) {
            if (is_v3_type(p.type)) {
                return true;
            }
        }
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v3(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v3(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (fn.taint_role != TaintRole::None || fn.typestate_op != TypestateOp::None) {
            return true;
        }
        if (is_v3_type(fn.ret_type)) {
            return true;
        }
        for (const auto& p : fn.params) {
            if (is_v3_type(p.type)) {
                return true;
            }
        }
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v3(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v3(e)) return true;
        }
        if (stmts_use_v3(fn.body)) {
            return true;
        }
    }
    for (const auto& t : mod.tests) {
        for (const auto& a : t.args) {
            if (expr_uses_v3(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v3(*t.expected_ret)) {
            return true;
        }
    }
    return false;
}

bool uses_v4_features(const TelosModule& mod) noexcept {
    if (!mod.globals.empty()) {
        return true;
    }
    for (const auto& s : mod.structs) {
        for (const auto& f : s.fields) {
            if (is_v4_type(f.type)) return true;
        }
        for (const auto& inv : s.invariants) {
            if (expr_uses_v4(inv)) return true;
        }
    }
    for (const auto& e : mod.enums) {
        for (const auto& v : e.variants) {
            if (v.payload.has_value() && is_v4_type(*v.payload)) return true;
        }
    }
    for (const auto& ext : mod.externs) {
        if ((ext.effects & EffectBits::Thread) != 0) return true;
        if (is_v4_type(ext.ret_type)) return true;
        for (const auto& p : ext.params) {
            if (is_v4_type(p.type)) return true;
        }
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v4(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v4(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if ((fn.effects & EffectBits::Thread) != 0) return true;
        if (is_v4_type(fn.ret_type)) return true;
        for (const auto& p : fn.params) {
            if (is_v4_type(p.type)) return true;
        }
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v4(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v4(e)) return true;
        }
        if (stmts_use_v4(fn.body)) return true;
    }
    for (const auto& t : mod.tests) {
        for (const auto& a : t.args) {
            if (expr_uses_v4(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v4(*t.expected_ret)) {
            return true;
        }
    }
    return false;
}

bool uses_v5_features(const TelosModule& mod) noexcept {
    if (!mod.imports.empty()) {
        return true;
    }
    for (const auto& s : mod.structs) {
        if (s.visibility != Visibility::Private) return true;
        for (const auto& f : s.fields) {
            if (has_qualified_ref_type(f.type)) return true;
        }
        for (const auto& inv : s.invariants) {
            if (expr_uses_v5(inv)) return true;
        }
    }
    for (const auto& e : mod.enums) {
        if (e.visibility != Visibility::Private) return true;
        for (const auto& v : e.variants) {
            if (v.payload.has_value() && has_qualified_ref_type(*v.payload)) return true;
        }
    }
    for (const auto& g : mod.globals) {
        if (g.visibility != Visibility::Private) return true;
        if (has_qualified_ref_type(g.type) || expr_uses_v5(g.init)) return true;
    }
    for (const auto& ext : mod.externs) {
        if (has_qualified_ref_type(ext.ret_type)) return true;
        for (const auto& p : ext.params) {
            if (has_qualified_ref_type(p.type)) return true;
        }
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v5(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v5(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (fn.visibility != Visibility::Private ||
            (fn.export_c && fn.visibility_explicit)) {
            return true;
        }
        if (has_qualified_ref_type(fn.ret_type)) return true;
        for (const auto& p : fn.params) {
            if (has_qualified_ref_type(p.type)) return true;
        }
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v5(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v5(e)) return true;
        }
        if (stmts_use_v5(fn.body)) return true;
    }
    for (const auto& t : mod.tests) {
        if (t.target_fn_id.find("::") != std::string::npos) return true;
        for (const auto& a : t.args) {
            if (expr_uses_v5(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v5(*t.expected_ret)) return true;
    }
    return false;
}

bool uses_v6_features(const TelosModule& mod) noexcept {
    for (const auto& s : mod.structs) {
        if (!s.type_params.empty()) return true;
        for (const auto& f : s.fields) {
            if (has_v6_type(f.type)) return true;
        }
        for (const auto& inv : s.invariants) {
            if (expr_uses_v6(inv)) return true;
        }
    }
    for (const auto& e : mod.enums) {
        for (const auto& v : e.variants) {
            if (v.payload.has_value() && has_v6_type(*v.payload)) return true;
        }
    }
    for (const auto& g : mod.globals) {
        if (has_v6_type(g.type) || expr_uses_v6(g.init)) return true;
    }
    for (const auto& ext : mod.externs) {
        if (has_v6_type(ext.ret_type)) return true;
        for (const auto& p : ext.params) {
            if (has_v6_type(p.type)) return true;
        }
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v6(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v6(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (!fn.type_params.empty()) return true;
        if (has_v6_type(fn.ret_type)) return true;
        for (const auto& p : fn.params) {
            if (has_v6_type(p.type)) return true;
        }
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v6(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v6(e)) return true;
        }
        if (stmts_use_v6(fn.body)) return true;
    }
    for (const auto& t : mod.tests) {
        for (const auto& a : t.args) {
            if (expr_uses_v6(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v6(*t.expected_ret)) return true;
    }
    return false;
}

bool uses_v7_features(const TelosModule& mod) noexcept {
    for (const auto& s : mod.structs) {
        if (s.align_bytes > 0 || s.is_linear) return true;
        for (const auto& f : s.fields) {
            if (f.align_bytes > 0 || has_v7_type(f.type)) return true;
        }
        for (const auto& inv : s.invariants) {
            if (expr_uses_v7(inv)) return true;
        }
    }
    for (const auto& e : mod.enums) {
        for (const auto& v : e.variants) {
            if (v.payload.has_value() && has_v7_type(*v.payload)) return true;
        }
    }
    for (const auto& g : mod.globals) {
        if (has_v7_type(g.type) || expr_uses_v7(g.init)) return true;
    }
    for (const auto& ext : mod.externs) {
        if (has_v7_type(ext.ret_type)) return true;
        for (const auto& p : ext.params) {
            if (has_v7_type(p.type)) return true;
        }
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v7(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v7(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (has_v7_type(fn.ret_type)) return true;
        for (const auto& p : fn.params) {
            if (has_v7_type(p.type)) return true;
        }
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v7(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v7(e)) return true;
        }
        if (stmts_use_v7(fn.body)) return true;
    }
    for (const auto& t : mod.tests) {
        for (const auto& a : t.args) {
            if (expr_uses_v7(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v7(*t.expected_ret)) return true;
    }
    return false;
}

bool uses_v8_features(const TelosModule& mod) noexcept {
    for (const auto& s : mod.structs) {
        for (const auto& f : s.fields) {
            if (has_v8_type(f.type)) return true;
        }
        for (const auto& inv : s.invariants) {
            if (expr_uses_v8(inv)) return true;
        }
    }
    for (const auto& e : mod.enums) {
        for (const auto& v : e.variants) {
            if (v.payload.has_value() && has_v8_type(*v.payload)) return true;
        }
    }
    for (const auto& g : mod.globals) {
        if (has_v8_type(g.type) || expr_uses_v8(g.init)) return true;
    }
    for (const auto& ext : mod.externs) {
        if (has_v8_type(ext.ret_type)) return true;
        for (const auto& p : ext.params) {
            if (has_v8_type(p.type)) return true;
        }
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v8(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v8(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (has_v8_type(fn.ret_type)) return true;
        for (const auto& p : fn.params) {
            if (has_v8_type(p.type)) return true;
        }
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v8(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v8(e)) return true;
        }
        if (stmts_use_v8(fn.body)) return true;
    }
    for (const auto& t : mod.tests) {
        for (const auto& a : t.args) {
            if (expr_uses_v8(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v8(*t.expected_ret)) return true;
    }
    return false;
}

bool uses_v9_features(const TelosModule& mod) noexcept {
    for (const auto& s : mod.structs) {
        for (const auto& f : s.fields) {
            if (has_v9_type(f.type)) return true;
        }
        for (const auto& inv : s.invariants) {
            if (expr_uses_v9(inv)) return true;
        }
    }
    for (const auto& e : mod.enums) {
        for (const auto& v : e.variants) {
            if (v.payload.has_value() && has_v9_type(*v.payload)) return true;
        }
    }
    for (const auto& g : mod.globals) {
        if (has_v9_type(g.type) || expr_uses_v9(g.init)) return true;
    }
    for (const auto& ext : mod.externs) {
        if (has_v9_type(ext.ret_type)) return true;
        for (const auto& p : ext.params) {
            if (has_v9_type(p.type)) return true;
        }
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v9(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v9(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (has_v9_type(fn.ret_type)) return true;
        for (const auto& p : fn.params) {
            if (has_v9_type(p.type)) return true;
        }
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v9(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v9(e)) return true;
        }
        if (stmts_use_v9(fn.body)) return true;
    }
    for (const auto& t : mod.tests) {
        for (const auto& a : t.args) {
            if (expr_uses_v9(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v9(*t.expected_ret)) return true;
    }
    return false;
}

bool uses_v10_features(const TelosModule& mod) noexcept {
    for (const auto& s : mod.structs) {
        for (const auto& inv : s.invariants) {
            if (expr_uses_v10(inv)) return true;
        }
    }
    for (const auto& g : mod.globals) {
        if (expr_uses_v10(g.init)) return true;
    }
    for (const auto& ext : mod.externs) {
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v10(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v10(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (fn.decreases_expr.has_value()) return true;
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v10(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v10(e)) return true;
        }
        if (stmts_use_v10(fn.body)) return true;
    }
    for (const auto& t : mod.tests) {
        for (const auto& a : t.args) {
            if (expr_uses_v10(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v10(*t.expected_ret)) return true;
    }
    return false;
}

bool uses_v11_features(const TelosModule& mod) noexcept {
    for (const auto& s : mod.structs) {
        if (s.repr_c) return true;
        for (const auto& inv : s.invariants) {
            if (expr_uses_v11(inv)) return true;
        }
    }
    for (const auto& g : mod.globals) {
        if (expr_uses_v11(g.init)) return true;
    }
    for (const auto& ext : mod.externs) {
        for (const auto& e : ext.requires_exprs) {
            if (expr_uses_v11(e)) return true;
        }
        for (const auto& e : ext.ensures_exprs) {
            if (expr_uses_v11(e)) return true;
        }
    }
    for (const auto& fn : mod.functions) {
        if (fn.decreases_expr.has_value() && expr_uses_v11(*fn.decreases_expr)) return true;
        for (const auto& e : fn.requires_exprs) {
            if (expr_uses_v11(e)) return true;
        }
        for (const auto& e : fn.ensures_exprs) {
            if (expr_uses_v11(e)) return true;
        }
        if (stmts_use_v11(fn.body)) return true;
    }
    for (const auto& t : mod.tests) {
        for (const auto& a : t.args) {
            if (expr_uses_v11(a)) return true;
        }
        if (t.expected_ret.has_value() && expr_uses_v11(*t.expected_ret)) return true;
    }
    return false;
}

bool uses_v12_features(const TelosModule& mod) noexcept {
    for (const auto& s : mod.structs) {
        if (!s.invariants.empty()) {
            return true;
        }
    }
    return false;
}

bool uses_v13_features(const TelosModule& mod) noexcept {
    for (const auto& fn : mod.functions) {
        if (fn.constant_time) {
            return true;
        }
        for (const auto& p : fn.params) {
            if (p.secret) {
                return true;
            }
        }
    }
    for (const auto& ext : mod.externs) {
        for (const auto& p : ext.params) {
            if (p.secret) {
                return true;
            }
        }
    }
    return false;
}

TelosModule make_hello_world_module() {
    TelosModule mod;
    mod.ir_version = 1;
    mod.module_name = "hello";

    ExternFuncDecl puts_decl;
    puts_decl.id = "extern:puts";
    puts_decl.c_name = "puts";
    puts_decl.params = {ParamDecl{"s", TelosType{TypeKind::StrZ}}};
    puts_decl.ret_type = TelosType{TypeKind::I32};
    puts_decl.effects = EffectBits::Ffi | EffectBits::Io;
    mod.externs.push_back(std::move(puts_decl));

    FuncDecl main_fn;
    main_fn.id = "fn:main";
    main_fn.name = "main";
    main_fn.export_c = true;
    main_fn.params = {};
    main_fn.ret_type = TelosType{TypeKind::I32};
    main_fn.effects = EffectBits::Ffi | EffectBits::Io;
    main_fn.body.push_back(Stmt::ExprStmt{
        Expr::make_call("extern:puts", {Expr::make_str_z("Hello, World!")}),
    });
    main_fn.body.push_back(Stmt::Return{Expr::make_i32(0)});
    mod.functions.push_back(std::move(main_fn));

    return mod;
}

}  // namespace telos
