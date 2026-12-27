#pragma once

#include <bit>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace telos {

inline constexpr std::string_view kTelosVersion = "1.0.0";
inline constexpr uint32_t kMaxIrVersion = 13;
inline constexpr uint32_t kMaxTypeDepth = 16;

enum class TypeKind : uint8_t {
    Void,
    Bool,
    I32,
    I64,
    U8,
    StrZ,
    Struct,
    Enum,
    Result,
    Slice,
    Own,
    Ref,
    MutRef,
    Handle,
    U32,
    U64,
    F32,
    F64,
    MutSlice,
    Box,
    Buf,
    Mutex,
    Atomic,
    ThreadHandle,
    TypeParam,
    TypeApp,
    StackBuf,
    Arena,
    FnPtr,
    CondVar,
    RwLock,
    Arc,
    Vec,
};

struct TelosType {
    TypeKind kind = TypeKind::Void;
    std::string name;                    // Struct / Enum / Handle / TypeParam / TypeApp name
    std::unique_ptr<TelosType> elem;     // Slice<T>, Own<T>, Ref<T>, MutRef<T>, StackBuf<T,N>, RwLock<T>, Arc<T>, FnPtr ret, Result ok T
    std::unique_ptr<TelosType> err_type; // Result err E
    std::vector<TelosType> type_args;    // TypeApp<T, U, ...>
    std::vector<TelosType> fn_params;    // FnPtr parameter types
    uint32_t fn_effects = 0;             // FnPtr effect upper-bound bitmask
    uint64_t array_len = 0;              // StackBuf<T, N> static length N
    bool is_linear = false;              // Linear must-consume Handle<Tag>

    TelosType() = default;
    TelosType(TypeKind k) : kind(k) {}
    TelosType(const TelosType& other);
    TelosType& operator=(const TelosType& other);
    TelosType(TelosType&& other) noexcept = default;
    TelosType& operator=(TelosType&& other) noexcept = default;
    ~TelosType() = default;

    bool operator==(const TelosType& other) const;

    static TelosType make_primitive(TypeKind k) { return TelosType{k}; }
    static TelosType make_struct(std::string n);
    static TelosType make_enum(std::string n);
    static TelosType make_result(TelosType ok_t, TelosType err_t);
    static TelosType make_slice(TelosType elem_t);
    static TelosType make_own(TelosType elem_t);
    static TelosType make_ref(TelosType elem_t);
    static TelosType make_mut_ref(TelosType elem_t);
    static TelosType make_handle(std::string tag);
    static TelosType make_linear_handle(std::string tag);
    static TelosType make_mut_slice(TelosType elem_t);
    static TelosType make_box(TelosType elem_t);
    static TelosType make_buf(TelosType elem_t);
    static TelosType make_stack_buf(TelosType elem_t, uint64_t len);
    static TelosType make_mutex(TelosType elem_t);
    static TelosType make_atomic(TelosType elem_t);
    static TelosType make_thread_handle(TelosType ret_t);
    static TelosType make_type_param(std::string n);
    static TelosType make_type_app(std::string n, std::vector<TelosType> args);
    static TelosType make_fn_ptr(std::vector<TelosType> params,
                                 TelosType ret_t,
                                 uint32_t effects = 0);
    static TelosType make_condvar();
    static TelosType make_rwlock(TelosType elem_t);
    static TelosType make_arc(TelosType elem_t);
    static TelosType make_vec(TelosType elem_t);
};

enum class TaintRole : uint8_t {
    None,
    Source,
    Sink,
    Sanitizer,
};

enum class TypestateOp : uint8_t {
    None,
    Open,
    Use,
    Close,
};

enum class Visibility : uint8_t {
    Private = 0,
    Public  = 1,
};

struct ImportDecl {
    std::string module_name;           // Target module name in workspace
    std::string alias;                 // Local qualifier (defaults to module_name if empty)
    std::vector<std::string> symbols;  // Empty => import all Public declarations

    [[nodiscard]] std::string_view effective_alias() const noexcept {
        return alias.empty() ? std::string_view(module_name) : std::string_view(alias);
    }

    bool operator==(const ImportDecl&) const = default;
};

struct QualifiedName {
    std::string_view alias;
    std::string_view local;

    bool operator==(const QualifiedName&) const = default;
};

struct FieldDecl {
    std::string name;
    TelosType type{};
    uint32_t align_bytes = 0;

    bool operator==(const FieldDecl&) const = default;
};

struct VariantDecl {
    std::string name;
    std::optional<TelosType> payload;

    bool operator==(const VariantDecl&) const = default;
};

struct EnumDecl {
    std::string name;
    std::vector<VariantDecl> variants;
    Visibility visibility = Visibility::Private;

    bool operator==(const EnumDecl&) const = default;
};

namespace EffectBits {
inline constexpr uint32_t Pure     = 0;
inline constexpr uint32_t ReadMem  = 1u << 0;
inline constexpr uint32_t WriteMem = 1u << 1;
inline constexpr uint32_t Alloc    = 1u << 2;
inline constexpr uint32_t Lock     = 1u << 3;
inline constexpr uint32_t Io       = 1u << 4;
inline constexpr uint32_t Ffi      = 1u << 5;
inline constexpr uint32_t Thread   = 1u << 6;
inline constexpr uint32_t AllKnown = ReadMem | WriteMem | Alloc | Lock | Io | Ffi | Thread;
}  // namespace EffectBits

enum class MemoryOrder : uint8_t {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
};

struct LegacyOrigin {
    std::string repo;
    std::string usr;
    std::string legacy_symbol;

    bool operator==(const LegacyOrigin&) const = default;
};

enum class UnaryOp : uint8_t {
    Neg,
    Not,
    BitNot,
    BitCtz,
    BitClz,
    BitPopcnt,
    BitBswap,
};

enum class BinaryOp : uint8_t {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Neq,
    Lt,
    Lte,
    Gt,
    Gte,
    And,
    Or,
};

struct Expr {
    struct LitBool {
        bool value = false;
        bool operator==(const LitBool&) const = default;
    };

    struct LitI32 {
        int32_t value = 0;
        bool operator==(const LitI32&) const = default;
    };

    struct LitI64 {
        int64_t value = 0;
        bool operator==(const LitI64&) const = default;
    };

    struct LitStrZ {
        std::string value;
        bool operator==(const LitStrZ&) const = default;
    };

    struct Var {
        std::string name;
        bool operator==(const Var&) const = default;
    };

    struct Unary {
        UnaryOp op = UnaryOp::Neg;
        std::unique_ptr<Expr> operand;

        bool operator==(const Unary& other) const;
    };

    struct Binary {
        BinaryOp op = BinaryOp::Add;
        std::unique_ptr<Expr> lhs;
        std::unique_ptr<Expr> rhs;

        bool operator==(const Binary& other) const;
    };

    struct Call {
        std::string callee_id;
        std::vector<Expr> args;
        std::vector<TelosType> type_args{};

        bool operator==(const Call& other) const;
    };

    struct StructInit {
        std::string type_name;
        std::vector<Expr> field_values;
        std::vector<TelosType> type_args{};

        bool operator==(const StructInit& other) const;
    };

    struct FieldGet {
        std::unique_ptr<Expr> base;
        std::string field_name;

        bool operator==(const FieldGet& other) const;
    };

    struct EnumInit {
        std::string enum_name;
        std::string variant_name;
        std::unique_ptr<Expr> payload;  // null when unit variant

        bool operator==(const EnumInit& other) const;
    };

    struct OkExpr {
        TelosType ok_type{};
        TelosType err_type{};
        std::unique_ptr<Expr> value;

        bool operator==(const OkExpr& other) const;
    };

    struct ErrExpr {
        TelosType ok_type{};
        TelosType err_type{};
        std::unique_ptr<Expr> value;

        bool operator==(const ErrExpr& other) const;
    };

    struct SliceLen {
        std::unique_ptr<Expr> slice;

        bool operator==(const SliceLen& other) const;
    };

    struct SliceIndex {
        std::unique_ptr<Expr> slice;
        std::unique_ptr<Expr> index;

        bool operator==(const SliceIndex& other) const;
    };

    struct SubSlice {
        std::unique_ptr<Expr> slice;
        std::unique_ptr<Expr> start;
        std::unique_ptr<Expr> len;

        bool operator==(const SubSlice& other) const;
    };

    struct SliceLoadLe {
        TelosType target_type{};
        std::unique_ptr<Expr> slice;
        std::unique_ptr<Expr> offset;

        bool operator==(const SliceLoadLe& other) const;
    };

    struct Borrow {
        std::string var_name;

        bool operator==(const Borrow&) const = default;
    };

    struct BorrowMut {
        std::string var_name;

        bool operator==(const BorrowMut&) const = default;
    };

    struct Deref {
        std::unique_ptr<Expr> operand;

        bool operator==(const Deref& other) const;
    };

    struct LitU32 {
        uint32_t value = 0;
        bool operator==(const LitU32&) const = default;
    };

    struct LitU64 {
        uint64_t value = 0;
        bool operator==(const LitU64&) const = default;
    };

    struct LitF32 {
        float value = 0.0f;
        bool operator==(const LitF32& other) const noexcept {
            return std::bit_cast<uint32_t>(value) == std::bit_cast<uint32_t>(other.value);
        }
    };

    struct LitF64 {
        double value = 0.0;
        bool operator==(const LitF64& other) const noexcept {
            return std::bit_cast<uint64_t>(value) == std::bit_cast<uint64_t>(other.value);
        }
    };

    struct Cast {
        TelosType target_type{};
        std::unique_ptr<Expr> operand;

        bool operator==(const Cast& other) const;
    };

    struct BitCast {
        TelosType target_type{};
        std::unique_ptr<Expr> operand;

        bool operator==(const BitCast& other) const;
    };

    struct BoxNew {
        TelosType elem_type{};
        std::unique_ptr<Expr> value;

        bool operator==(const BoxNew& other) const;
    };

    struct BufAlloc {
        TelosType elem_type{};
        std::unique_ptr<Expr> len;
        uint32_t align_bytes = 0;

        bool operator==(const BufAlloc& other) const;
    };

    struct StackBufZero {
        TelosType elem_type{};
        uint64_t len = 0;

        bool operator==(const StackBufZero&) const = default;
    };

    struct ArenaCreate {
        std::unique_ptr<Expr> cap;
        uint32_t align_bytes = 0;

        bool operator==(const ArenaCreate& other) const;
    };

    struct ArenaAlloc {
        std::string var_name;
        TelosType elem_type{};
        std::unique_ptr<Expr> len;
        uint32_t align_bytes = 0;

        bool operator==(const ArenaAlloc& other) const;
    };

    struct ArenaUsed {
        std::unique_ptr<Expr> arena;

        bool operator==(const ArenaUsed& other) const;
    };

    struct ArenaCap {
        std::unique_ptr<Expr> arena;

        bool operator==(const ArenaCap& other) const;
    };

    struct BufLen {
        std::unique_ptr<Expr> buf;

        bool operator==(const BufLen& other) const;
    };

    struct BufAsSlice {
        std::string var_name;

        bool operator==(const BufAsSlice&) const = default;
    };

    struct BufAsMutSlice {
        std::string var_name;

        bool operator==(const BufAsMutSlice&) const = default;
    };

    struct MutexNew {
        TelosType elem_type{};
        std::unique_ptr<Expr> init;

        bool operator==(const MutexNew& other) const;
    };

    struct AtomicNew {
        TelosType elem_type{};
        std::unique_ptr<Expr> init;

        bool operator==(const AtomicNew& other) const;
    };

    struct AtomicLoad {
        std::unique_ptr<Expr> target;
        MemoryOrder order = MemoryOrder::SeqCst;

        bool operator==(const AtomicLoad& other) const;
    };

    struct AtomicFetchAdd {
        std::unique_ptr<Expr> target;
        std::unique_ptr<Expr> delta;
        MemoryOrder order = MemoryOrder::SeqCst;

        bool operator==(const AtomicFetchAdd& other) const;
    };

    struct AtomicCas {
        std::unique_ptr<Expr> target;
        std::unique_ptr<Expr> expected;
        std::unique_ptr<Expr> desired;
        MemoryOrder success_order = MemoryOrder::SeqCst;
        MemoryOrder failure_order = MemoryOrder::Acquire;

        bool operator==(const AtomicCas& other) const;
    };

    struct Spawn {
        std::string callee_id;
        std::vector<Expr> args;

        bool operator==(const Spawn& other) const;
    };

    struct Join {
        std::string handle_var;

        bool operator==(const Join&) const = default;
    };

    struct FnAddr {
        std::string callee_id;

        bool operator==(const FnAddr&) const = default;
    };

    struct FnPtrNull {
        TelosType fn_ptr_type{};

        bool operator==(const FnPtrNull&) const = default;
    };

    struct FnPtrIsNull {
        std::unique_ptr<Expr> operand;

        bool operator==(const FnPtrIsNull& other) const;
    };

    struct CallIndirect {
        std::unique_ptr<Expr> callee;
        std::vector<Expr> args;

        bool operator==(const CallIndirect& other) const;
    };

    struct CondVarNew {
        bool operator==(const CondVarNew&) const = default;
    };

    struct CondVarWaitTimeout {
        std::unique_ptr<Expr> condvar;
        std::unique_ptr<Expr> mutex;
        std::unique_ptr<Expr> timeout_ns;

        bool operator==(const CondVarWaitTimeout& other) const;
    };

    struct RwLockNew {
        TelosType elem_type{};
        std::unique_ptr<Expr> init;

        bool operator==(const RwLockNew& other) const;
    };

    struct ArcNew {
        TelosType elem_type{};
        std::unique_ptr<Expr> value;

        bool operator==(const ArcNew& other) const;
    };

    struct ArcClone {
        std::unique_ptr<Expr> arc;

        bool operator==(const ArcClone& other) const;
    };

    struct ArcDeref {
        std::unique_ptr<Expr> arc;

        bool operator==(const ArcDeref& other) const;
    };

    struct ArcStrongCount {
        std::unique_ptr<Expr> arc;

        bool operator==(const ArcStrongCount& other) const;
    };

    struct ClockMonotonicNs {
        bool operator==(const ClockMonotonicNs&) const = default;
    };

    struct ClockRealtimeNs {
        bool operator==(const ClockRealtimeNs&) const = default;
    };

    // IR v9: Growable Vec<T>, Arc custom drop + raw handle bridge, atomic swap/sub, C-ABI raw slice & OS intrinsics
    struct VecNew {
        TelosType elem_type{};
        bool operator==(const VecNew&) const = default;
    };

    struct VecLen {
        std::unique_ptr<Expr> vec;
        bool operator==(const VecLen& other) const;
    };

    struct VecCap {
        std::unique_ptr<Expr> vec;
        bool operator==(const VecCap& other) const;
    };

    struct VecPush {
        std::unique_ptr<Expr> vec;
        std::unique_ptr<Expr> value;
        bool operator==(const VecPush& other) const;
    };

    struct VecPop {
        std::unique_ptr<Expr> vec;
        bool operator==(const VecPop& other) const;
    };

    struct VecGet {
        std::unique_ptr<Expr> vec;
        std::unique_ptr<Expr> index;
        bool operator==(const VecGet& other) const;
    };

    struct VecBorrow {
        std::unique_ptr<Expr> vec;
        std::unique_ptr<Expr> index;
        bool operator==(const VecBorrow& other) const;
    };

    struct VecBorrowMut {
        std::unique_ptr<Expr> vec;
        std::unique_ptr<Expr> index;
        bool operator==(const VecBorrowMut& other) const;
    };

    struct VecRemove {
        std::unique_ptr<Expr> vec;
        std::unique_ptr<Expr> index;
        bool operator==(const VecRemove& other) const;
    };

    struct VecAsSlice {
        std::unique_ptr<Expr> vec;
        bool operator==(const VecAsSlice& other) const;
    };

    struct VecAsMutSlice {
        std::unique_ptr<Expr> vec;
        bool operator==(const VecAsMutSlice& other) const;
    };

    struct ArcNewWithDrop {
        TelosType elem_type{};
        std::unique_ptr<Expr> value;
        std::unique_ptr<Expr> drop_fn;
        bool operator==(const ArcNewWithDrop& other) const;
    };

    struct ArcIntoRaw {
        std::unique_ptr<Expr> arc;
        std::string tag;
        bool operator==(const ArcIntoRaw& other) const;
    };

    struct ArcFromRaw {
        TelosType elem_type{};
        std::unique_ptr<Expr> raw;
        bool operator==(const ArcFromRaw& other) const;
    };

    struct ArcBorrowRaw {
        TelosType elem_type{};
        std::unique_ptr<Expr> raw;
        bool operator==(const ArcBorrowRaw& other) const;
    };

    struct ArcCloneRaw {
        TelosType elem_type{};
        std::unique_ptr<Expr> raw;
        bool operator==(const ArcCloneRaw& other) const;
    };

    struct AtomicFetchSub {
        std::unique_ptr<Expr> target;
        std::unique_ptr<Expr> delta;
        MemoryOrder order = MemoryOrder::SeqCst;
        bool operator==(const AtomicFetchSub& other) const;
    };

    struct AtomicSwap {
        std::unique_ptr<Expr> target;
        std::unique_ptr<Expr> value;
        MemoryOrder order = MemoryOrder::SeqCst;
        bool operator==(const AtomicSwap& other) const;
    };

    struct HandleNull {
        std::string tag;
        bool operator==(const HandleNull&) const = default;
    };

    struct HandleIsNull {
        std::unique_ptr<Expr> operand;
        bool operator==(const HandleIsNull& other) const;
    };

    struct RawPtrAsSlice {
        std::unique_ptr<Expr> ptr;
        std::unique_ptr<Expr> len;
        bool operator==(const RawPtrAsSlice& other) const;
    };

    struct RawPtrAsMutSlice {
        std::unique_ptr<Expr> ptr;
        std::unique_ptr<Expr> len;
        bool operator==(const RawPtrAsMutSlice& other) const;
    };

    struct SliceAsRawPtr {
        std::unique_ptr<Expr> slice;
        bool operator==(const SliceAsRawPtr& other) const;
    };

    struct OsErrnoGet {
        bool operator==(const OsErrnoGet&) const = default;
    };

    struct CpuCount {
        bool operator==(const CpuCount&) const = default;
    };

    struct AlignedAllocBytes {
        std::unique_ptr<Expr> align;
        std::unique_ptr<Expr> size;
        bool operator==(const AlignedAllocBytes& other) const;
    };

    // IR v10: Byte strings/slices, bulk Vec ops, BE & 16-bit slice load/store
    struct StrzAsSlice {
        std::unique_ptr<Expr> operand;
        bool operator==(const StrzAsSlice& other) const;
    };

    struct SliceCmp {
        std::unique_ptr<Expr> a;
        std::unique_ptr<Expr> b;
        bool operator==(const SliceCmp& other) const;
    };

    struct SliceEq {
        std::unique_ptr<Expr> a;
        std::unique_ptr<Expr> b;
        bool operator==(const SliceEq& other) const;
    };

    struct SliceFindByte {
        std::unique_ptr<Expr> slice;
        std::unique_ptr<Expr> needle;
        bool operator==(const SliceFindByte& other) const;
    };

    struct VecReserve {
        std::unique_ptr<Expr> vec;
        std::unique_ptr<Expr> additional;
        bool operator==(const VecReserve& other) const;
    };

    struct VecExtendSlice {
        std::unique_ptr<Expr> vec;
        std::unique_ptr<Expr> src;
        bool operator==(const VecExtendSlice& other) const;
    };

    struct SliceLoadBe {
        TelosType target_type{};
        std::unique_ptr<Expr> slice;
        std::unique_ptr<Expr> offset;
        bool operator==(const SliceLoadBe& other) const;
    };

    struct SliceLoadU16 {
        bool big_endian = false;
        std::unique_ptr<Expr> slice;
        std::unique_ptr<Expr> offset;
        bool operator==(const SliceLoadU16& other) const;
    };

    // IR v11: C-FFI out-params, raw pointer arithmetic/load/store, sizeof_type
    struct VarAddrMut {
        std::string var_name;
        bool operator==(const VarAddrMut&) const = default;
    };

    struct RawPtrOffset {
        std::unique_ptr<Expr> ptr;
        std::unique_ptr<Expr> byte_offset;
        bool operator==(const RawPtrOffset& other) const;
    };

    struct RawPtrLoadPtr {
        std::unique_ptr<Expr> ptr;
        bool operator==(const RawPtrLoadPtr& other) const;
    };

    struct RawPtrLoadScalar {
        TelosType value_type{};  // u32 or u64
        std::unique_ptr<Expr> ptr;
        bool operator==(const RawPtrLoadScalar& other) const;
    };

    struct SizeofType {
        TelosType target_type{};
        bool operator==(const SizeofType&) const = default;
    };

    using Variant = std::variant<
        LitBool,
        LitI32,
        LitI64,
        LitStrZ,
        Var,
        Unary,
        Binary,
        Call,
        StructInit,
        FieldGet,
        EnumInit,
        OkExpr,
        ErrExpr,
        SliceLen,
        SliceIndex,
        SubSlice,
        SliceLoadLe,
        Borrow,
        BorrowMut,
        Deref,
        LitU32,
        LitU64,
        LitF32,
        LitF64,
        Cast,
        BitCast,
        BoxNew,
        BufAlloc,
        StackBufZero,
        ArenaCreate,
        ArenaAlloc,
        ArenaUsed,
        ArenaCap,
        BufLen,
        BufAsSlice,
        BufAsMutSlice,
        MutexNew,
        AtomicNew,
        AtomicLoad,
        AtomicFetchAdd,
        AtomicCas,
        Spawn,
        Join,
        FnAddr,
        FnPtrNull,
        FnPtrIsNull,
        CallIndirect,
        CondVarNew,
        CondVarWaitTimeout,
        RwLockNew,
        ArcNew,
        ArcClone,
        ArcDeref,
        ArcStrongCount,
        ClockMonotonicNs,
        ClockRealtimeNs,
        VecNew,
        VecLen,
        VecCap,
        VecPush,
        VecPop,
        VecGet,
        VecBorrow,
        VecBorrowMut,
        VecRemove,
        VecAsSlice,
        VecAsMutSlice,
        ArcNewWithDrop,
        ArcIntoRaw,
        ArcFromRaw,
        ArcBorrowRaw,
        ArcCloneRaw,
        AtomicFetchSub,
        AtomicSwap,
        HandleNull,
        HandleIsNull,
        RawPtrAsSlice,
        RawPtrAsMutSlice,
        SliceAsRawPtr,
        OsErrnoGet,
        CpuCount,
        AlignedAllocBytes,
        StrzAsSlice,
        SliceCmp,
        SliceEq,
        SliceFindByte,
        VecReserve,
        VecExtendSlice,
        SliceLoadBe,
        SliceLoadU16,
        VarAddrMut,
        RawPtrOffset,
        RawPtrLoadPtr,
        RawPtrLoadScalar,
        SizeofType>;

    Variant node = LitI32{0};

    Expr();
    Expr(LitBool v);
    Expr(LitI32 v);
    Expr(LitI64 v);
    Expr(LitStrZ v);
    Expr(Var v);
    Expr(Unary v);
    Expr(Binary v);
    Expr(Call v);
    Expr(StructInit v);
    Expr(FieldGet v);
    Expr(EnumInit v);
    Expr(OkExpr v);
    Expr(ErrExpr v);
    Expr(SliceLen v);
    Expr(SliceIndex v);
    Expr(SubSlice v);
    Expr(SliceLoadLe v);
    Expr(Borrow v);
    Expr(BorrowMut v);
    Expr(Deref v);
    Expr(LitU32 v);
    Expr(LitU64 v);
    Expr(LitF32 v);
    Expr(LitF64 v);
    Expr(Cast v);
    Expr(BitCast v);
    Expr(BoxNew v);
    Expr(BufAlloc v);
    Expr(StackBufZero v);
    Expr(ArenaCreate v);
    Expr(ArenaAlloc v);
    Expr(ArenaUsed v);
    Expr(ArenaCap v);
    Expr(BufLen v);
    Expr(BufAsSlice v);
    Expr(BufAsMutSlice v);
    Expr(MutexNew v);
    Expr(AtomicNew v);
    Expr(AtomicLoad v);
    Expr(AtomicFetchAdd v);
    Expr(AtomicCas v);
    Expr(Spawn v);
    Expr(Join v);
    Expr(FnAddr v);
    Expr(FnPtrNull v);
    Expr(FnPtrIsNull v);
    Expr(CallIndirect v);
    Expr(CondVarNew v);
    Expr(CondVarWaitTimeout v);
    Expr(RwLockNew v);
    Expr(ArcNew v);
    Expr(ArcClone v);
    Expr(ArcDeref v);
    Expr(ArcStrongCount v);
    Expr(ClockMonotonicNs v);
    Expr(ClockRealtimeNs v);
    Expr(VecNew v);
    Expr(VecLen v);
    Expr(VecCap v);
    Expr(VecPush v);
    Expr(VecPop v);
    Expr(VecGet v);
    Expr(VecBorrow v);
    Expr(VecBorrowMut v);
    Expr(VecRemove v);
    Expr(VecAsSlice v);
    Expr(VecAsMutSlice v);
    Expr(ArcNewWithDrop v);
    Expr(ArcIntoRaw v);
    Expr(ArcFromRaw v);
    Expr(ArcBorrowRaw v);
    Expr(ArcCloneRaw v);
    Expr(AtomicFetchSub v);
    Expr(AtomicSwap v);
    Expr(HandleNull v);
    Expr(HandleIsNull v);
    Expr(RawPtrAsSlice v);
    Expr(RawPtrAsMutSlice v);
    Expr(SliceAsRawPtr v);
    Expr(OsErrnoGet v);
    Expr(CpuCount v);
    Expr(AlignedAllocBytes v);
    Expr(StrzAsSlice v);
    Expr(SliceCmp v);
    Expr(SliceEq v);
    Expr(SliceFindByte v);
    Expr(VecReserve v);
    Expr(VecExtendSlice v);
    Expr(SliceLoadBe v);
    Expr(SliceLoadU16 v);
    Expr(VarAddrMut v);
    Expr(RawPtrOffset v);
    Expr(RawPtrLoadPtr v);
    Expr(RawPtrLoadScalar v);
    Expr(SizeofType v);
    explicit Expr(Variant v);

    Expr(const Expr& other);
    Expr& operator=(const Expr& other);
    Expr(Expr&& other) noexcept;
    Expr& operator=(Expr&& other) noexcept;
    ~Expr();

    [[nodiscard]] Expr clone() const;
    bool operator==(const Expr& other) const;

    static Expr make_bool(bool value);
    static Expr make_i32(int32_t value);
    static Expr make_i64(int64_t value);
    static Expr make_str_z(std::string value);
    static Expr make_var(std::string name);
    static Expr make_unary(UnaryOp op, Expr operand);
    static Expr make_binary(BinaryOp op, Expr lhs, Expr rhs);
    static Expr make_call(std::string callee_id,
                          std::vector<Expr> args = {},
                          std::vector<TelosType> type_args = {});
    static Expr make_struct_init(std::string type_name,
                                 std::vector<Expr> field_values = {},
                                 std::vector<TelosType> type_args = {});
    static Expr make_field_get(Expr base, std::string field_name);
    static Expr make_enum_init(std::string enum_name,
                               std::string variant_name,
                               std::optional<Expr> payload = std::nullopt);
    static Expr make_ok(TelosType ok_type, TelosType err_type, Expr value);
    static Expr make_err(TelosType ok_type, TelosType err_type, Expr value);
    static Expr make_slice_len(Expr slice);
    static Expr make_slice_index(Expr slice, Expr index);
    static Expr make_subslice(Expr slice, Expr start, Expr len);
    static Expr make_slice_load_le(TelosType target_type, Expr slice, Expr offset);
    static Expr make_borrow(std::string var_name);
    static Expr make_borrow_mut(std::string var_name);
    static Expr make_deref(Expr operand);
    static Expr make_u32(uint32_t value);
    static Expr make_u64(uint64_t value);
    static Expr make_f32(float value);
    static Expr make_f64(double value);
    static Expr make_cast(TelosType target_type, Expr operand);
    static Expr make_bitcast(TelosType target_type, Expr operand);
    static Expr make_box_new(TelosType elem_type, Expr value);
    static Expr make_buf_alloc(TelosType elem_type, Expr len, uint32_t align_bytes = 0);
    static Expr make_stack_buf_zero(TelosType elem_type, uint64_t len);
    static Expr make_arena_create(Expr cap, uint32_t align_bytes = 0);
    static Expr make_arena_alloc(std::string var_name,
                                 TelosType elem_type,
                                 Expr len,
                                 uint32_t align_bytes = 0);
    static Expr make_arena_used(Expr arena);
    static Expr make_arena_cap(Expr arena);
    static Expr make_buf_len(Expr buf);
    static Expr make_buf_as_slice(std::string var_name);
    static Expr make_buf_as_mut_slice(std::string var_name);
    static Expr make_mutex_new(TelosType elem_type, Expr init);
    static Expr make_atomic_new(TelosType elem_type, Expr init);
    static Expr make_atomic_load(Expr target, MemoryOrder order = MemoryOrder::SeqCst);
    static Expr make_atomic_fetch_add(Expr target, Expr delta, MemoryOrder order = MemoryOrder::SeqCst);
    static Expr make_atomic_cas(Expr target,
                                Expr expected,
                                Expr desired,
                                MemoryOrder success_order = MemoryOrder::SeqCst,
                                MemoryOrder failure_order = MemoryOrder::Acquire);
    static Expr make_spawn(std::string callee_id, std::vector<Expr> args = {});
    static Expr make_join(std::string handle_var);
    static Expr make_fn_addr(std::string callee_id);
    static Expr make_fn_ptr_null(TelosType fn_ptr_type);
    static Expr make_fn_ptr_is_null(Expr operand);
    static Expr make_call_indirect(Expr callee, std::vector<Expr> args = {});
    static Expr make_condvar_new();
    static Expr make_condvar_wait_timeout(Expr condvar, Expr mutex, Expr timeout_ns);
    static Expr make_rwlock_new(TelosType elem_type, Expr init);
    static Expr make_arc_new(TelosType elem_type, Expr value);
    static Expr make_arc_clone(Expr arc);
    static Expr make_arc_deref(Expr arc);
    static Expr make_arc_strong_count(Expr arc);
    static Expr make_clock_monotonic_ns();
    static Expr make_clock_realtime_ns();
    static Expr make_vec_new(TelosType elem_type);
    static Expr make_vec_len(Expr vec);
    static Expr make_vec_cap(Expr vec);
    static Expr make_vec_push(Expr vec, Expr value);
    static Expr make_vec_pop(Expr vec);
    static Expr make_vec_get(Expr vec, Expr index);
    static Expr make_vec_borrow(Expr vec, Expr index);
    static Expr make_vec_borrow_mut(Expr vec, Expr index);
    static Expr make_vec_remove(Expr vec, Expr index);
    static Expr make_vec_as_slice(Expr vec);
    static Expr make_vec_as_mut_slice(Expr vec);
    static Expr make_arc_new_with_drop(TelosType elem_type, Expr value, Expr drop_fn);
    static Expr make_arc_into_raw(Expr arc, std::string tag);
    static Expr make_arc_from_raw(TelosType elem_type, Expr raw);
    static Expr make_arc_borrow_raw(TelosType elem_type, Expr raw);
    static Expr make_arc_clone_raw(TelosType elem_type, Expr raw);
    static Expr make_atomic_fetch_sub(Expr target, Expr delta, MemoryOrder order = MemoryOrder::SeqCst);
    static Expr make_atomic_swap(Expr target, Expr value, MemoryOrder order = MemoryOrder::SeqCst);
    static Expr make_handle_null(std::string tag);
    static Expr make_handle_is_null(Expr operand);
    static Expr make_raw_ptr_as_slice(Expr ptr, Expr len);
    static Expr make_raw_ptr_as_mut_slice(Expr ptr, Expr len);
    static Expr make_slice_as_raw_ptr(Expr slice);
    static Expr make_os_errno_get();
    static Expr make_cpu_count();
    static Expr make_aligned_alloc_bytes(Expr align, Expr size);
    static Expr make_strz_as_slice(Expr operand);
    static Expr make_slice_cmp(Expr a, Expr b);
    static Expr make_slice_eq(Expr a, Expr b);
    static Expr make_slice_find_byte(Expr slice, Expr needle);
    static Expr make_vec_reserve(Expr vec, Expr additional);
    static Expr make_vec_extend_slice(Expr vec, Expr src);
    static Expr make_slice_load_be(TelosType target_type, Expr slice, Expr offset);
    static Expr make_slice_load_u16(bool big_endian, Expr slice, Expr offset);
    static Expr make_var_addr_mut(std::string var_name);
    static Expr make_raw_ptr_offset(Expr ptr, Expr byte_offset);
    static Expr make_raw_ptr_load_ptr(Expr ptr);
    static Expr make_raw_ptr_load_scalar(TelosType value_type, Expr ptr);
    static Expr make_sizeof_type(TelosType target_type);
};

struct StructDecl {
    std::string name;
    std::vector<FieldDecl> fields;
    Visibility visibility = Visibility::Private;
    std::vector<std::string> type_params{};
    uint32_t align_bytes = 0;
    bool is_linear = false;
    bool repr_c = false;
    std::vector<Expr> invariants{};

    bool operator==(const StructDecl&) const = default;
};

struct Stmt;

struct MatchArm {
    std::string variant_name;
    std::optional<std::string> bind_name;
    std::vector<Stmt> body;

    MatchArm();
    MatchArm(std::string variant_name_,
             std::optional<std::string> bind_name_,
             std::vector<Stmt> body_);
    MatchArm(const MatchArm& other);
    MatchArm& operator=(const MatchArm& other);
    MatchArm(MatchArm&& other) noexcept;
    MatchArm& operator=(MatchArm&& other) noexcept;
    ~MatchArm();

    bool operator==(const MatchArm& other) const;
};

struct Stmt {
    struct Let {
        std::string name;
        TelosType type{};
        std::optional<Expr> init;

        bool operator==(const Let& other) const;
    };

    struct Assign {
        std::string name;
        Expr value;

        bool operator==(const Assign& other) const;
    };

    struct If {
        Expr cond;
        std::vector<Stmt> then_body;
        std::vector<Stmt> else_body;

        bool operator==(const If& other) const;
    };

    struct While {
        Expr cond;
        std::vector<Expr> invariants;
        std::optional<Expr> decreases;
        std::vector<Stmt> body;

        bool operator==(const While& other) const;
    };

    struct Return {
        std::optional<Expr> value;

        bool operator==(const Return& other) const;
    };

    struct ExprStmt {
        Expr expr;

        bool operator==(const ExprStmt& other) const;
    };

    struct FieldSet {
        std::string var_name;
        std::string field_name;
        Expr value;

        bool operator==(const FieldSet& other) const;
    };

    struct DerefAssign {
        std::string var_name;
        Expr value;

        bool operator==(const DerefAssign& other) const;
    };

    struct Match {
        Expr scrutinee;
        std::vector<MatchArm> arms;

        bool operator==(const Match& other) const;
    };

    struct SliceSet {
        std::string var_name;
        Expr index;
        Expr value;

        bool operator==(const SliceSet& other) const;
    };

    struct SliceCopy {
        Expr dst;
        Expr dst_ofs;
        Expr src;
        Expr src_ofs;
        Expr len;

        bool operator==(const SliceCopy& other) const;
    };

    struct SliceStoreLe {
        TelosType value_type{};
        std::string var_name;
        Expr offset;
        Expr value;

        bool operator==(const SliceStoreLe& other) const;
    };

    struct AtomicStore {
        Expr target;
        Expr value;
        MemoryOrder order = MemoryOrder::SeqCst;

        bool operator==(const AtomicStore& other) const;
    };

    struct WithLock {
        Expr mutex_expr;
        std::string guard_name;
        std::vector<Stmt> body;

        bool operator==(const WithLock& other) const;
    };

    struct ArenaReset {
        std::string var_name;

        bool operator==(const ArenaReset&) const = default;
    };

    struct CondVarWait {
        Expr condvar;
        Expr mutex;

        bool operator==(const CondVarWait& other) const;
    };

    struct CondVarNotify {
        Expr condvar;
        bool all = false;

        bool operator==(const CondVarNotify& other) const;
    };

    struct WithReadLock {
        Expr rwlock_expr;
        std::string guard_name;
        std::vector<Stmt> body;

        bool operator==(const WithReadLock& other) const;
    };

    struct WithWriteLock {
        Expr rwlock_expr;
        std::string guard_name;
        std::vector<Stmt> body;

        bool operator==(const WithWriteLock& other) const;
    };

    struct VecSet {
        Expr vec;
        Expr index;
        Expr value;

        bool operator==(const VecSet& other) const;
    };

    struct VecClear {
        Expr vec;

        bool operator==(const VecClear& other) const;
    };

    struct OsErrnoSet {
        Expr value;

        bool operator==(const OsErrnoSet& other) const;
    };

    struct ThreadYield {
        bool operator==(const ThreadYield&) const = default;
    };

    struct AlignedFreeBytes {
        Expr ptr;

        bool operator==(const AlignedFreeBytes& other) const;
    };

    // IR v10 statements
    struct SliceFill {
        Expr dst;
        Expr value;

        bool operator==(const SliceFill& other) const;
    };

    struct VecTruncate {
        Expr vec;
        Expr new_len;

        bool operator==(const VecTruncate& other) const;
    };

    struct SliceStoreBe {
        TelosType value_type{};
        std::string var_name;
        Expr offset;
        Expr value;

        bool operator==(const SliceStoreBe& other) const;
    };

    struct SliceStoreU16 {
        bool big_endian = false;
        std::string var_name;
        Expr offset;
        Expr value;

        bool operator==(const SliceStoreU16& other) const;
    };

    struct ThreadSleepNs {
        Expr ns;

        bool operator==(const ThreadSleepNs& other) const;
    };

    // IR v11: Raw pointer store statements for C-FFI out-params & struct tables
    struct RawPtrStorePtr {
        Expr ptr;
        Expr value;

        bool operator==(const RawPtrStorePtr& other) const;
    };

    struct RawPtrStoreScalar {
        TelosType value_type{};  // u32 or u64
        Expr ptr;
        Expr value;

        bool operator==(const RawPtrStoreScalar& other) const;
    };

    using Variant = std::variant<
        Let,
        Assign,
        If,
        While,
        Return,
        ExprStmt,
        FieldSet,
        DerefAssign,
        Match,
        SliceSet,
        SliceCopy,
        SliceStoreLe,
        AtomicStore,
        WithLock,
        ArenaReset,
        CondVarWait,
        CondVarNotify,
        WithReadLock,
        WithWriteLock,
        VecSet,
        VecClear,
        OsErrnoSet,
        ThreadYield,
        AlignedFreeBytes,
        SliceFill,
        VecTruncate,
        SliceStoreBe,
        SliceStoreU16,
        ThreadSleepNs,
        RawPtrStorePtr,
        RawPtrStoreScalar>;

    Variant node = Return{std::nullopt};

    Stmt();
    Stmt(Let v);
    Stmt(Assign v);
    Stmt(If v);
    Stmt(While v);
    Stmt(Return v);
    Stmt(ExprStmt v);
    Stmt(FieldSet v);
    Stmt(DerefAssign v);
    Stmt(Match v);
    Stmt(SliceSet v);
    Stmt(SliceCopy v);
    Stmt(SliceStoreLe v);
    Stmt(AtomicStore v);
    Stmt(WithLock v);
    Stmt(ArenaReset v);
    Stmt(CondVarWait v);
    Stmt(CondVarNotify v);
    Stmt(WithReadLock v);
    Stmt(WithWriteLock v);
    Stmt(VecSet v);
    Stmt(VecClear v);
    Stmt(OsErrnoSet v);
    Stmt(ThreadYield v);
    Stmt(AlignedFreeBytes v);
    Stmt(SliceFill v);
    Stmt(VecTruncate v);
    Stmt(SliceStoreBe v);
    Stmt(SliceStoreU16 v);
    Stmt(ThreadSleepNs v);
    Stmt(RawPtrStorePtr v);
    Stmt(RawPtrStoreScalar v);
    explicit Stmt(Variant v);

    Stmt(const Stmt& other);
    Stmt& operator=(const Stmt& other);
    Stmt(Stmt&& other) noexcept;
    Stmt& operator=(Stmt&& other) noexcept;
    ~Stmt();

    [[nodiscard]] Stmt clone() const;
    bool operator==(const Stmt& other) const;

    static Stmt make_while(Expr cond,
                           std::vector<Expr> invariants = {},
                           std::optional<Expr> decreases = std::nullopt,
                           std::vector<Stmt> body = {});
    static Stmt make_field_set(std::string var_name, std::string field_name, Expr value);
    static Stmt make_deref_assign(std::string var_name, Expr value);
    static Stmt make_match(Expr scrutinee, std::vector<MatchArm> arms = {});
    static Stmt make_slice_set(std::string var_name, Expr index, Expr value);
    static Stmt make_slice_copy(Expr dst, Expr dst_ofs, Expr src, Expr src_ofs, Expr len);
    static Stmt make_slice_store_le(TelosType value_type,
                                    std::string var_name,
                                    Expr offset,
                                    Expr value);
    static Stmt make_atomic_store(Expr target, Expr value, MemoryOrder order = MemoryOrder::SeqCst);
    static Stmt make_with_lock(Expr mutex_expr,
                               std::string guard_name,
                               std::vector<Stmt> body = {});
    static Stmt make_arena_reset(std::string var_name);
    static Stmt make_condvar_wait(Expr condvar, Expr mutex);
    static Stmt make_condvar_notify(Expr condvar, bool all);
    static Stmt make_with_read_lock(Expr rwlock_expr,
                                    std::string guard_name,
                                    std::vector<Stmt> body = {});
    static Stmt make_with_write_lock(Expr rwlock_expr,
                                     std::string guard_name,
                                     std::vector<Stmt> body = {});
    static Stmt make_vec_set(Expr vec, Expr index, Expr value);
    static Stmt make_vec_clear(Expr vec);
    static Stmt make_os_errno_set(Expr value);
    static Stmt make_thread_yield();
    static Stmt make_aligned_free_bytes(Expr ptr);
    static Stmt make_slice_fill(Expr dst, Expr value);
    static Stmt make_vec_truncate(Expr vec, Expr new_len);
    static Stmt make_slice_store_be(TelosType value_type,
                                    std::string var_name,
                                    Expr offset,
                                    Expr value);
    static Stmt make_slice_store_u16(bool big_endian,
                                     std::string var_name,
                                     Expr offset,
                                     Expr value);
    static Stmt make_thread_sleep_ns(Expr ns);
    static Stmt make_raw_ptr_store_ptr(Expr ptr, Expr value);
    static Stmt make_raw_ptr_store_scalar(TelosType value_type, Expr ptr, Expr value);
};

struct GlobalDecl {
    std::string id;
    std::string name;
    TelosType type{};
    Expr init;
    Visibility visibility = Visibility::Private;

    bool operator==(const GlobalDecl&) const = default;
};

struct ParamDecl {
    std::string name;
    TelosType type{};
    bool secret = false;

    bool operator==(const ParamDecl&) const = default;
};

struct ExternFuncDecl {
    std::string id;
    std::string c_name;
    std::vector<ParamDecl> params;
    TelosType ret_type{};
    uint32_t effects = EffectBits::Pure;
    std::vector<Expr> requires_exprs{};
    std::vector<Expr> ensures_exprs{};
    TaintRole taint_role = TaintRole::None;
    TypestateOp typestate_op = TypestateOp::None;

    bool operator==(const ExternFuncDecl&) const = default;
};

struct FuncDecl {
    std::string id;
    std::string name;
    bool export_c = false;
    std::vector<ParamDecl> params;
    TelosType ret_type{};
    uint32_t effects = EffectBits::Pure;
    std::optional<LegacyOrigin> origin;
    std::vector<Expr> requires_exprs;
    std::vector<Expr> ensures_exprs;
    std::vector<Stmt> body;
    TaintRole taint_role = TaintRole::None;
    TypestateOp typestate_op = TypestateOp::None;
    Visibility visibility = Visibility::Private;
    bool visibility_explicit = false;
    std::vector<std::string> type_params{};
    std::optional<Expr> decreases_expr{};
    bool constant_time = false;

    bool operator==(const FuncDecl& other) const {
        return id == other.id && name == other.name && export_c == other.export_c &&
               constant_time == other.constant_time &&
               params == other.params && ret_type == other.ret_type && effects == other.effects &&
               origin == other.origin && requires_exprs == other.requires_exprs &&
               ensures_exprs == other.ensures_exprs && decreases_expr == other.decreases_expr &&
               body == other.body && taint_role == other.taint_role &&
               typestate_op == other.typestate_op && visibility == other.visibility &&
               type_params == other.type_params;
    }
};

struct TestDecl {
    std::string id;
    std::string target_fn_id;
    std::vector<Expr> args;
    std::optional<Expr> expected_ret;
    bool synthesized = false;

    bool operator==(const TestDecl&) const = default;
};

struct TelosModule {
    uint32_t ir_version = 1;
    std::string module_name;
    std::vector<ExternFuncDecl> externs;
    std::vector<FuncDecl> functions;
    std::vector<TestDecl> tests{};
    std::vector<StructDecl> structs{};
    std::vector<EnumDecl> enums{};
    std::vector<GlobalDecl> globals{};
    std::vector<ImportDecl> imports{};

    bool operator==(const TelosModule&) const = default;
};

struct SymbolRename {
    std::string id;
    std::string new_name;

    bool operator==(const SymbolRename&) const = default;
};

struct TelosPatch {
    std::vector<ExternFuncDecl> upsert_externs;
    std::vector<FuncDecl> upsert_functions;
    std::vector<std::string> remove_symbol_ids;
    std::vector<SymbolRename> rename_symbols;
    std::vector<TestDecl> upsert_tests{};
    std::vector<std::string> remove_test_ids{};
    std::vector<StructDecl> upsert_structs{};
    std::vector<std::string> remove_struct_names{};
    std::vector<EnumDecl> upsert_enums{};
    std::vector<std::string> remove_enum_names{};
    std::vector<GlobalDecl> upsert_globals{};
    std::vector<std::string> remove_global_ids{};
    std::vector<ImportDecl> upsert_imports{};
    std::vector<std::string> remove_import_modules{};

    bool operator==(const TelosPatch&) const = default;
};

// Conversion helpers
[[nodiscard]] std::string_view primitive_type_to_string(TypeKind k) noexcept;
[[nodiscard]] std::string type_to_string(const TelosType& t);
[[nodiscard]] std::optional<TelosType> string_to_type(std::string_view s) noexcept;

[[nodiscard]] std::string_view taint_role_to_string(TaintRole role) noexcept;
[[nodiscard]] std::optional<TaintRole> string_to_taint_role(std::string_view s) noexcept;

[[nodiscard]] std::string_view typestate_op_to_string(TypestateOp op) noexcept;
[[nodiscard]] std::optional<TypestateOp> string_to_typestate_op(std::string_view s) noexcept;

[[nodiscard]] std::string_view memory_order_to_string(MemoryOrder order) noexcept;
[[nodiscard]] std::optional<MemoryOrder> string_to_memory_order(std::string_view s) noexcept;

[[nodiscard]] std::string_view visibility_to_string(Visibility vis) noexcept;
[[nodiscard]] std::optional<Visibility> string_to_visibility(std::string_view s) noexcept;

[[nodiscard]] std::optional<QualifiedName> split_qualified_name(std::string_view s) noexcept;

[[nodiscard]] std::vector<std::string> effects_to_names(uint32_t effects);
[[nodiscard]] std::optional<uint32_t> name_to_effect_bit(std::string_view name) noexcept;
[[nodiscard]] std::optional<uint32_t> names_to_effects(std::span<const std::string_view> names) noexcept;

[[nodiscard]] std::string_view unary_op_to_string(UnaryOp op) noexcept;
[[nodiscard]] std::optional<UnaryOp> string_to_unary_op(std::string_view s) noexcept;

[[nodiscard]] std::string_view binary_op_to_string(BinaryOp op) noexcept;
[[nodiscard]] std::optional<BinaryOp> string_to_binary_op(std::string_view s) noexcept;

[[nodiscard]] bool uses_v2_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v3_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v4_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v5_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v6_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v7_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v8_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v9_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v10_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v11_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v12_features(const TelosModule& mod) noexcept;
[[nodiscard]] bool uses_v13_features(const TelosModule& mod) noexcept;

[[nodiscard]] TelosModule make_hello_world_module();

}  // namespace telos
