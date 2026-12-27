#include "telos/contract_explainer.hpp"

#include "telos/codec.hpp"
#include "z3_common.hpp"

#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace telos {

std::string_view contract_strength_name(ContractStrength s) noexcept {
    switch (s) {
        case ContractStrength::Strong:
            return "strong";
        case ContractStrength::Partial:
            return "partial";
        case ContractStrength::Unconstrained:
            return "unconstrained";
        case ContractStrength::Vacuous:
            return "vacuous";
        case ContractStrength::Tautological:
            return "tautological";
    }
    return "unconstrained";
}

namespace {

// ============================================================================
// Deterministic AST -> Plain-English Renderer
// ============================================================================

constexpr int kPrecOr = 1;
constexpr int kPrecAnd = 2;
constexpr int kPrecCmp = 3;
constexpr int kPrecBitOr = 4;
constexpr int kPrecBitXor = 5;
constexpr int kPrecBitAnd = 6;
constexpr int kPrecShift = 7;
constexpr int kPrecAdd = 8;
constexpr int kPrecMul = 9;
constexpr int kPrecUnary = 10;
constexpr int kPrecAtom = 11;

int binary_precedence(BinaryOp op) noexcept {
    switch (op) {
        case BinaryOp::Or:
            return kPrecOr;
        case BinaryOp::And:
            return kPrecAnd;
        case BinaryOp::Eq:
        case BinaryOp::Neq:
        case BinaryOp::Lt:
        case BinaryOp::Lte:
        case BinaryOp::Gt:
        case BinaryOp::Gte:
            return kPrecCmp;
        case BinaryOp::BitOr:
            return kPrecBitOr;
        case BinaryOp::BitXor:
            return kPrecBitXor;
        case BinaryOp::BitAnd:
            return kPrecBitAnd;
        case BinaryOp::Shl:
        case BinaryOp::Shr:
            return kPrecShift;
        case BinaryOp::Add:
        case BinaryOp::Sub:
            return kPrecAdd;
        case BinaryOp::Mul:
        case BinaryOp::Div:
        case BinaryOp::Rem:
            return kPrecMul;
    }
    return kPrecAtom;
}

std::string_view binary_english_op(BinaryOp op) noexcept {
    switch (op) {
        case BinaryOp::Add:
            return "+";
        case BinaryOp::Sub:
            return "-";
        case BinaryOp::Mul:
            return "*";
        case BinaryOp::Div:
            return "/";
        case BinaryOp::Rem:
            return "%";
        case BinaryOp::BitAnd:
            return "&";
        case BinaryOp::BitOr:
            return "|";
        case BinaryOp::BitXor:
            return "^";
        case BinaryOp::Shl:
            return "<<";
        case BinaryOp::Shr:
            return ">>";
        case BinaryOp::Eq:
            return "==";
        case BinaryOp::Neq:
            return "!=";
        case BinaryOp::Lt:
            return "<";
        case BinaryOp::Lte:
            return "<=";
        case BinaryOp::Gt:
            return ">";
        case BinaryOp::Gte:
            return ">=";
        case BinaryOp::And:
            return "and";
        case BinaryOp::Or:
            return "or";
    }
    return "?";
}

struct BoundView {
    const Expr* target = nullptr;
    const Expr* bound = nullptr;
    bool is_lower = false;   // true: target >= / > bound; false: target <= / < bound
    bool inclusive = false;  // true: >= or <=; false: > or <
};

// Extract both possible orientations of a comparison (lhs vs rhs, and rhs vs lhs)
// so range detection recognizes both (x >= lo && x <= hi) and (lo <= x && x <= hi).
std::vector<BoundView> extract_bounds(const Expr& expr) {
    std::vector<BoundView> out;
    const auto* bin = std::get_if<Expr::Binary>(&expr.node);
    if (bin == nullptr || bin->lhs == nullptr || bin->rhs == nullptr) {
        return out;
    }
    switch (bin->op) {
        case BinaryOp::Gte:
            out.push_back(BoundView{bin->lhs.get(), bin->rhs.get(), true, true});
            out.push_back(BoundView{bin->rhs.get(), bin->lhs.get(), false, true});
            break;
        case BinaryOp::Gt:
            out.push_back(BoundView{bin->lhs.get(), bin->rhs.get(), true, false});
            out.push_back(BoundView{bin->rhs.get(), bin->lhs.get(), false, false});
            break;
        case BinaryOp::Lte:
            out.push_back(BoundView{bin->lhs.get(), bin->rhs.get(), false, true});
            out.push_back(BoundView{bin->rhs.get(), bin->lhs.get(), true, true});
            break;
        case BinaryOp::Lt:
            out.push_back(BoundView{bin->lhs.get(), bin->rhs.get(), false, false});
            out.push_back(BoundView{bin->rhs.get(), bin->lhs.get(), true, false});
            break;
        default:
            break;
    }
    return out;
}

std::string format_float_clean(double v) {
    if (std::isnan(v)) {
        return "NaN";
    }
    if (std::isinf(v)) {
        return v < 0.0 ? "-Inf" : "Inf";
    }
    char buf[64];
    auto [ptr, ec] = std::to_chars(buf, buf + sizeof(buf), v);
    if (ec == std::errc{}) {
        return std::string(buf, ptr);
    }
    return std::to_string(v);
}

std::string quote_string(std::string_view s) {
    std::string out;
    out.reserve(s.size() + 2);
    out.push_back('"');
    for (char c : s) {
        if (c == '"' || c == '\\') {
            out.push_back('\\');
        }
        out.push_back(c);
    }
    out.push_back('"');
    return out;
}

std::string render_expr_impl(const Expr& expr, int parent_prec, uint32_t depth) {
    if (depth > kMaxIrDepth) {
        return "...";
    }

    auto maybe_paren = [&](std::string s, int my_prec) -> std::string {
        if (my_prec < parent_prec) {
            return "(" + std::move(s) + ")";
        }
        return s;
    };

    return std::visit(
        [&](const auto& node) -> std::string {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::LitBool>) {
                return node.value ? "true" : "false";
            } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                return std::to_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                return format_float_clean(static_cast<double>(node.value));
            } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                return format_float_clean(node.value);
            } else if constexpr (std::is_same_v<T, Expr::LitStrZ>) {
                return quote_string(node.value);
            } else if constexpr (std::is_same_v<T, Expr::Var>) {
                if (node.name == "result") {
                    return "return value";
                }
                return node.name;
            } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                if (!node.operand) {
                    return "?";
                }
                switch (node.op) {
                    case UnaryOp::Neg:
                        return maybe_paren("-" + render_expr_impl(*node.operand, kPrecUnary, depth + 1),
                                           kPrecUnary);
                    case UnaryOp::Not: {
                        const std::string inner = render_expr_impl(*node.operand, kPrecUnary, depth + 1);
                        return maybe_paren("not " + inner, kPrecUnary);
                    }
                    case UnaryOp::BitNot:
                        return maybe_paren("~" + render_expr_impl(*node.operand, kPrecUnary, depth + 1),
                                           kPrecUnary);
                    case UnaryOp::BitCtz:
                        return "ctz(" + render_expr_impl(*node.operand, 0, depth + 1) + ")";
                    case UnaryOp::BitClz:
                        return "clz(" + render_expr_impl(*node.operand, 0, depth + 1) + ")";
                    case UnaryOp::BitPopcnt:
                        return "popcnt(" + render_expr_impl(*node.operand, 0, depth + 1) + ")";
                    case UnaryOp::BitBswap:
                        return "bswap(" + render_expr_impl(*node.operand, 0, depth + 1) + ")";
                }
                return encode_expr_sexpr(expr);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (!node.lhs || !node.rhs) {
                    return "?";
                }
                // Detect range idioms: (a >= lo && a <= hi), (a >= lo && a < hi), etc.
                if (node.op == BinaryOp::And) {
                    const auto lhs_bounds = extract_bounds(*node.lhs);
                    const auto rhs_bounds = extract_bounds(*node.rhs);
                    for (const auto& lb : lhs_bounds) {
                        for (const auto& rb : rhs_bounds) {
                            if (lb.is_lower == rb.is_lower) {
                                continue;
                            }
                            if (*lb.target == *rb.target) {
                                const BoundView& lo = lb.is_lower ? lb : rb;
                                const BoundView& hi = lb.is_lower ? rb : lb;
                                // Avoid absurd range idioms when target is a pure literal
                                const bool target_is_lit =
                                    std::holds_alternative<Expr::LitI32>(lo.target->node) ||
                                    std::holds_alternative<Expr::LitI64>(lo.target->node) ||
                                    std::holds_alternative<Expr::LitU32>(lo.target->node) ||
                                    std::holds_alternative<Expr::LitU64>(lo.target->node);
                                if (target_is_lit) {
                                    continue;
                                }
                                const std::string target_s = render_expr_impl(*lo.target, kPrecCmp, depth + 1);
                                const std::string lo_s = render_expr_impl(*lo.bound, kPrecCmp, depth + 1);
                                const std::string hi_s = render_expr_impl(*hi.bound, kPrecCmp, depth + 1);
                                std::string res;
                                if (lo.inclusive && hi.inclusive) {
                                    res = target_s + " is between " + lo_s + " and " + hi_s + " (inclusive)";
                                } else if (lo.inclusive && !hi.inclusive) {
                                    res = target_s + " is in [" + lo_s + ", " + hi_s + ")";
                                } else if (!lo.inclusive && hi.inclusive) {
                                    res = target_s + " is in (" + lo_s + ", " + hi_s + "]";
                                } else {
                                    res = target_s + " is strictly between " + lo_s + " and " + hi_s;
                                }
                                return maybe_paren(std::move(res), kPrecCmp);
                            }
                        }
                    }
                }

                const int my_prec = binary_precedence(node.op);
                const std::string lhs_s = render_expr_impl(*node.lhs, my_prec, depth + 1);
                // Right operand uses my_prec + 1 for non-associative ops (-, /, %, shifts)
                const bool non_assoc = (node.op == BinaryOp::Sub || node.op == BinaryOp::Div ||
                                        node.op == BinaryOp::Rem || node.op == BinaryOp::Shl ||
                                        node.op == BinaryOp::Shr);
                const std::string rhs_s =
                    render_expr_impl(*node.rhs, non_assoc ? (my_prec + 1) : my_prec, depth + 1);
                std::string res = lhs_s + " " + std::string(binary_english_op(node.op)) + " " + rhs_s;
                return maybe_paren(std::move(res), my_prec);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (!node.slice) {
                    return "<slice>.len";
                }
                return render_expr_impl(*node.slice, kPrecAtom, depth + 1) + ".len";
            } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                if (!node.vec) {
                    return "<vec>.len";
                }
                return render_expr_impl(*node.vec, kPrecAtom, depth + 1) + ".len";
            } else if constexpr (std::is_same_v<T, Expr::VecCap>) {
                if (!node.vec) {
                    return "<vec>.cap";
                }
                return render_expr_impl(*node.vec, kPrecAtom, depth + 1) + ".cap";
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (!node.buf) {
                    return "<buf>.len";
                }
                return render_expr_impl(*node.buf, kPrecAtom, depth + 1) + ".len";
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed>) {
                if (!node.arena) {
                    return "<arena>.used";
                }
                return render_expr_impl(*node.arena, kPrecAtom, depth + 1) + ".used";
            } else if constexpr (std::is_same_v<T, Expr::ArenaCap>) {
                if (!node.arena) {
                    return "<arena>.cap";
                }
                return render_expr_impl(*node.arena, kPrecAtom, depth + 1) + ".cap";
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (!node.slice || !node.index) {
                    return "<slice>[?]";
                }
                return render_expr_impl(*node.slice, kPrecAtom, depth + 1) + "[" +
                       render_expr_impl(*node.index, 0, depth + 1) + "]";
            } else if constexpr (std::is_same_v<T, Expr::VecGet>) {
                if (!node.vec || !node.index) {
                    return "<vec>[?]";
                }
                return render_expr_impl(*node.vec, kPrecAtom, depth + 1) + "[" +
                       render_expr_impl(*node.index, 0, depth + 1) + "]";
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (!node.slice || !node.start || !node.len) {
                    return "<subslice>";
                }
                return render_expr_impl(*node.slice, kPrecAtom, depth + 1) + "[" +
                       render_expr_impl(*node.start, 0, depth + 1) + "..+" +
                       render_expr_impl(*node.len, 0, depth + 1) + "]";
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (!node.base) {
                    return "." + node.field_name;
                }
                return render_expr_impl(*node.base, kPrecAtom, depth + 1) + "." + node.field_name;
            } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                if (!node.operand) {
                    return "*?";
                }
                return maybe_paren("*" + render_expr_impl(*node.operand, kPrecUnary, depth + 1),
                                   kPrecUnary);
            } else if constexpr (std::is_same_v<T, Expr::Borrow>) {
                return maybe_paren("&" + node.var_name, kPrecUnary);
            } else if constexpr (std::is_same_v<T, Expr::BorrowMut>) {
                return maybe_paren("&mut " + node.var_name, kPrecUnary);
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                std::string out = node.callee_id + "(";
                for (size_t i = 0; i < node.args.size(); ++i) {
                    if (i > 0) {
                        out += ", ";
                    }
                    out += render_expr_impl(node.args[i], 0, depth + 1);
                }
                out.push_back(')');
                return out;
            } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                if (!node.operand) {
                    return "cast<" + type_to_string(node.target_type) + ">(?)";
                }
                return maybe_paren(
                    render_expr_impl(*node.operand, kPrecUnary, depth + 1) + " as " +
                        type_to_string(node.target_type),
                    kPrecUnary);
            } else if constexpr (std::is_same_v<T, Expr::BitCast>) {
                if (!node.operand) {
                    return "bitcast<" + type_to_string(node.target_type) + ">(?)";
                }
                return "bitcast<" + type_to_string(node.target_type) + ">(" +
                       render_expr_impl(*node.operand, 0, depth + 1) + ")";
            } else if constexpr (std::is_same_v<T, Expr::HandleIsNull> ||
                                 std::is_same_v<T, Expr::FnPtrIsNull>) {
                if (!node.operand) {
                    return "? == null";
                }
                return maybe_paren(
                    render_expr_impl(*node.operand, kPrecCmp, depth + 1) + " == null",
                    kPrecCmp);
            } else if constexpr (std::is_same_v<T, Expr::SliceEq>) {
                if (!node.a || !node.b) {
                    return "? == ?";
                }
                return maybe_paren(
                    render_expr_impl(*node.a, kPrecCmp, depth + 1) + " == " +
                        render_expr_impl(*node.b, kPrecCmp, depth + 1),
                    kPrecCmp);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp>) {
                if (!node.a || !node.b) {
                    return "cmp(?, ?)";
                }
                return "cmp(" + render_expr_impl(*node.a, 0, depth + 1) + ", " +
                       render_expr_impl(*node.b, 0, depth + 1) + ")";
            } else if constexpr (std::is_same_v<T, Expr::ArcStrongCount>) {
                if (!node.arc) {
                    return "<arc>.strong_count";
                }
                return render_expr_impl(*node.arc, kPrecAtom, depth + 1) + ".strong_count";
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref>) {
                if (!node.arc) {
                    return "*<arc>";
                }
                return maybe_paren("*" + render_expr_impl(*node.arc, kPrecUnary, depth + 1),
                                   kPrecUnary);
            } else if constexpr (std::is_same_v<T, Expr::SizeofType>) {
                return "sizeof(" + type_to_string(node.target_type) + ")";
            } else {
                return encode_expr_sexpr(expr);
            }
        },
        expr.node);
}

// ============================================================================
// Signature, Effects, Loops, Security Summaries
// ============================================================================

bool fn_is_public(const FuncDecl& fn) noexcept {
    if (fn.visibility_explicit) {
        return fn.visibility == Visibility::Public;
    }
    return fn.visibility == Visibility::Public || fn.export_c;
}

std::string build_signature_display(const FuncDecl& fn) {
    std::string sig = "fn " + fn.name;
    if (!fn.type_params.empty()) {
        sig.push_back('<');
        for (size_t i = 0; i < fn.type_params.size(); ++i) {
            if (i > 0) {
                sig += ", ";
            }
            sig += fn.type_params[i];
        }
        sig.push_back('>');
    }
    sig.push_back('(');
    for (size_t i = 0; i < fn.params.size(); ++i) {
        if (i > 0) {
            sig += ", ";
        }
        sig += fn.params[i].name + ": " + type_to_string(fn.params[i].type);
    }
    sig += ") -> " + type_to_string(fn.ret_type);
    return sig;
}

void classify_effects(uint32_t effects,
                      std::vector<std::string>& allowed,
                      std::vector<std::string>& forbidden) {
    const uint32_t mask = effects & EffectBits::AllKnown;
    if (mask == EffectBits::Pure) {
        allowed.push_back("Pure (no side effects)");
    } else {
        if ((mask & EffectBits::ReadMem) != 0u) {
            allowed.push_back("Read memory");
        }
        if ((mask & EffectBits::WriteMem) != 0u) {
            allowed.push_back("Write memory");
        }
        if ((mask & EffectBits::Alloc) != 0u) {
            allowed.push_back("Heap allocation");
        }
        if ((mask & EffectBits::Io) != 0u) {
            allowed.push_back("I/O");
        }
        if ((mask & EffectBits::Ffi) != 0u) {
            allowed.push_back("C FFI");
        }
        if ((mask & EffectBits::Lock) != 0u) {
            allowed.push_back("Locking");
        }
        if ((mask & EffectBits::Thread) != 0u) {
            allowed.push_back("Threading");
        }
    }

    if ((mask & EffectBits::Alloc) == 0u) {
        forbidden.push_back("No heap allocation");
    }
    if ((mask & EffectBits::Io) == 0u) {
        forbidden.push_back("No I/O");
    }
    if ((mask & EffectBits::Ffi) == 0u) {
        forbidden.push_back("No C FFI");
    }
    if ((mask & EffectBits::WriteMem) == 0u) {
        forbidden.push_back("No memory mutation");
    }
    const bool no_lock = (mask & EffectBits::Lock) == 0u;
    const bool no_thread = (mask & EffectBits::Thread) == 0u;
    if (no_lock && no_thread) {
        forbidden.push_back("No locking/threading");
    } else if (no_lock) {
        forbidden.push_back("No locking");
    } else if (no_thread) {
        forbidden.push_back("No threading");
    }
}

void collect_loop_summaries_block(const std::vector<Stmt>& stmts,
                                  size_t& loop_idx,
                                  std::vector<std::string>& out,
                                  uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        return;
    }
    for (const auto& stmt : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::While>) {
                    ++loop_idx;
                    std::string summary =
                        "Loop #" + std::to_string(loop_idx) + " (while " +
                        render_expr_english(node.cond) + "): ";
                    if (!node.invariants.empty()) {
                        summary += "maintains ";
                        for (size_t i = 0; i < node.invariants.size(); ++i) {
                            if (i > 0) {
                                summary += ", ";
                            }
                            summary += render_expr_english(node.invariants[i]);
                        }
                    }
                    if (node.decreases.has_value()) {
                        if (!node.invariants.empty()) {
                            summary += "; ";
                        }
                        summary += "terminates via decreasing " +
                                   render_expr_english(*node.decreases);
                    }
                    if (node.invariants.empty() && !node.decreases.has_value()) {
                        summary += "no explicit invariant/decreases";
                    }
                    out.push_back(std::move(summary));
                    collect_loop_summaries_block(node.body, loop_idx, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::If>) {
                    collect_loop_summaries_block(node.then_body, loop_idx, out, depth + 1);
                    collect_loop_summaries_block(node.else_body, loop_idx, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    for (const auto& arm : node.arms) {
                        collect_loop_summaries_block(arm.body, loop_idx, out, depth + 1);
                    }
                } else if constexpr (std::is_same_v<T, Stmt::WithLock> ||
                                     std::is_same_v<T, Stmt::WithReadLock> ||
                                     std::is_same_v<T, Stmt::WithWriteLock>) {
                    collect_loop_summaries_block(node.body, loop_idx, out, depth + 1);
                }
            },
            stmt.node);
    }
}

void collect_security_notes(const FuncDecl& fn, std::vector<std::string>& notes) {
    switch (fn.taint_role) {
        case TaintRole::Source:
            notes.push_back("Taint source: return value is treated as untrusted tainted data");
            break;
        case TaintRole::Sink:
            notes.push_back("Taint sink: rejects untrusted tainted inputs without prior sanitization");
            break;
        case TaintRole::Sanitizer:
            notes.push_back("Taint sanitizer: clears taint on output");
            break;
        case TaintRole::None:
            break;
    }
    switch (fn.typestate_op) {
        case TypestateOp::Open:
            notes.push_back("Typestate opener: acquires a resource handle that must be closed");
            break;
        case TypestateOp::Use:
            notes.push_back("Typestate consumer: requires an open (non-closed) resource handle");
            break;
        case TypestateOp::Close:
            notes.push_back("Typestate closer: consumes and closes a resource handle");
            break;
        case TypestateOp::None:
            break;
    }
    for (const auto& p : fn.params) {
        if (p.type.kind == TypeKind::Handle && p.type.is_linear) {
            notes.push_back("Linear parameter '" + p.name + "' (" + type_to_string(p.type) +
                            "): must be consumed exactly once");
        }
    }
    if (fn.ret_type.kind == TypeKind::Handle && fn.ret_type.is_linear) {
        notes.push_back("Linear return (" + type_to_string(fn.ret_type) +
                        "): caller must consume/close returned handle");
    }
}

// ============================================================================
// Z3 Concrete Valid & Near-Miss Rejected Witness Synthesizer (ZERO LLVM!)
// ============================================================================

bool is_witness_scalar(TypeKind k) noexcept {
    switch (k) {
        case TypeKind::Bool:
        case TypeKind::I32:
        case TypeKind::I64:
        case TypeKind::U8:
        case TypeKind::U32:
        case TypeKind::U64:
        case TypeKind::F32:
        case TypeKind::F64:
            return true;
        default:
            return false;
    }
}

bool is_length_bearing(TypeKind k) noexcept {
    switch (k) {
        case TypeKind::Slice:
        case TypeKind::MutSlice:
        case TypeKind::Vec:
        case TypeKind::Buf:
        case TypeKind::StackBuf:
            return true;
        default:
            return false;
    }
}

struct SymParamVal {
    TelosType type{};
    std::optional<z3::expr> scalar;      // set for scalar types (and unwrapped refs to scalars)
    std::optional<z3::expr> slice_len;   // 64-bit signed BV >= 0 for slice/vec/buf
    std::map<std::string, SymParamVal> struct_fields;
};

const TelosType* unwrap_to_struct_type(const TelosType& ty) noexcept {
    const TelosType* cur = &ty;
    uint32_t hops = 0;
    while ((cur->kind == TypeKind::Ref || cur->kind == TypeKind::MutRef ||
            cur->kind == TypeKind::Own || cur->kind == TypeKind::Box ||
            cur->kind == TypeKind::Arc) &&
           cur->elem != nullptr && hops < kMaxTypeDepth) {
        cur = cur->elem.get();
        ++hops;
    }
    return cur;
}

std::unordered_map<std::string, const StructDecl*> build_struct_lookup(
    const TelosModule& mod,
    const ImportedSymbolTable* imports) {
    std::unordered_map<std::string, const StructDecl*> out;
    out.reserve(mod.structs.size() * 2 +
                (imports != nullptr ? imports->canonical_structs.size() * 2 : 0));
    for (const auto& st : mod.structs) {
        out.emplace(st.name, &st);
        if (!mod.module_name.empty()) {
            out.emplace(mod.module_name + "::" + st.name, &st);
        }
    }
    if (imports != nullptr) {
        for (const auto& [ckey, sd] : imports->canonical_structs) {
            out.emplace(ckey, &sd);
        }
        for (const auto& [alias, view] : imports->modules_by_alias) {
            for (const auto& st : view.structs) {
                const std::string ckey = view.module_name + "::" + st.name;
                const StructDecl* ptr = &st;
                if (const auto it = imports->canonical_structs.find(ckey);
                    it != imports->canonical_structs.end()) {
                    ptr = &it->second;
                }
                out.insert_or_assign(alias + "::" + st.name, ptr);
                out.try_emplace(ckey, ptr);
            }
        }
    }
    return out;
}

void qualify_expr_in_place(Expr& expr,
                           const Expr& receiver,
                           const std::unordered_set<std::string>& field_names,
                           uint32_t depth) {
    if (depth > kMaxIrDepth) {
        return;
    }
    if (const auto* v = std::get_if<Expr::Var>(&expr.node)) {
        if (field_names.contains(v->name)) {
            expr = Expr::make_field_get(receiver.clone(), v->name);
        }
        return;
    }
    std::visit(
        [&](auto& node) {
            using T = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<T, Expr::Unary> ||
                          std::is_same_v<T, Expr::Deref> ||
                          std::is_same_v<T, Expr::Cast> ||
                          std::is_same_v<T, Expr::BitCast> ||
                          std::is_same_v<T, Expr::FnPtrIsNull> ||
                          std::is_same_v<T, Expr::HandleIsNull> ||
                          std::is_same_v<T, Expr::StrzAsSlice>) {
                if (node.operand) qualify_expr_in_place(*node.operand, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                if (node.lhs) qualify_expr_in_place(*node.lhs, receiver, field_names, depth + 1);
                if (node.rhs) qualify_expr_in_place(*node.rhs, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::Call>) {
                for (auto& a : node.args) {
                    qualify_expr_in_place(a, receiver, field_names, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::StructInit>) {
                for (auto& fv : node.field_values) {
                    qualify_expr_in_place(fv, receiver, field_names, depth + 1);
                }
            } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                if (node.base) qualify_expr_in_place(*node.base, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::EnumInit>) {
                if (node.payload) qualify_expr_in_place(*node.payload, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::OkExpr> ||
                                 std::is_same_v<T, Expr::ErrExpr> ||
                                 std::is_same_v<T, Expr::BoxNew>) {
                if (node.value) qualify_expr_in_place(*node.value, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                if (node.slice) qualify_expr_in_place(*node.slice, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceIndex>) {
                if (node.slice) qualify_expr_in_place(*node.slice, receiver, field_names, depth + 1);
                if (node.index) qualify_expr_in_place(*node.index, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SubSlice>) {
                if (node.slice) qualify_expr_in_place(*node.slice, receiver, field_names, depth + 1);
                if (node.start) qualify_expr_in_place(*node.start, receiver, field_names, depth + 1);
                if (node.len) qualify_expr_in_place(*node.len, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceLoadLe> ||
                                 std::is_same_v<T, Expr::SliceLoadBe> ||
                                 std::is_same_v<T, Expr::SliceLoadU16>) {
                if (node.slice) qualify_expr_in_place(*node.slice, receiver, field_names, depth + 1);
                if (node.offset) qualify_expr_in_place(*node.offset, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceCmp> ||
                                 std::is_same_v<T, Expr::SliceEq>) {
                if (node.a) qualify_expr_in_place(*node.a, receiver, field_names, depth + 1);
                if (node.b) qualify_expr_in_place(*node.b, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::SliceFindByte>) {
                if (node.slice) qualify_expr_in_place(*node.slice, receiver, field_names, depth + 1);
                if (node.needle) qualify_expr_in_place(*node.needle, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                if (node.buf) qualify_expr_in_place(*node.buf, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArenaUsed> ||
                                 std::is_same_v<T, Expr::ArenaCap>) {
                if (node.arena) qualify_expr_in_place(*node.arena, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::ArcDeref> ||
                                 std::is_same_v<T, Expr::ArcStrongCount>) {
                if (node.arc) qualify_expr_in_place(*node.arc, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecLen> ||
                                 std::is_same_v<T, Expr::VecCap> ||
                                 std::is_same_v<T, Expr::VecAsSlice> ||
                                 std::is_same_v<T, Expr::VecAsMutSlice>) {
                if (node.vec) qualify_expr_in_place(*node.vec, receiver, field_names, depth + 1);
            } else if constexpr (std::is_same_v<T, Expr::VecGet> ||
                                 std::is_same_v<T, Expr::VecBorrow> ||
                                 std::is_same_v<T, Expr::VecBorrowMut>) {
                if (node.vec) qualify_expr_in_place(*node.vec, receiver, field_names, depth + 1);
                if (node.index) qualify_expr_in_place(*node.index, receiver, field_names, depth + 1);
            }
        },
        expr.node);
}

Expr qualify_struct_invariant_expr(const Expr& inv,
                                   const Expr& receiver,
                                   const std::unordered_set<std::string>& field_names) {
    Expr out = inv.clone();
    qualify_expr_in_place(out, receiver, field_names, 0);
    return out;
}

struct CollectedStructInvariant {
    std::string prefix;
    Expr qualified_expr;
    std::string english;
    std::string sexpr;
};

void collect_type_struct_invariants(
    const TelosType& type,
    const Expr& receiver,
    const std::string& target_desc,
    const std::unordered_map<std::string, const StructDecl*>& structs_by_name,
    std::vector<CollectedStructInvariant>& out,
    std::unordered_set<const StructDecl*>& active,
    uint32_t depth = 0) {
    if (depth > 4) {
        return;
    }
    const TelosType* cur = unwrap_to_struct_type(type);
    if (cur == nullptr || cur->kind != TypeKind::Struct) {
        return;
    }
    const auto it = structs_by_name.find(cur->name);
    if (it == structs_by_name.end() || it->second == nullptr) {
        return;
    }
    const StructDecl* sd = it->second;
    if (active.contains(sd)) {
        return;
    }
    active.insert(sd);

    std::unordered_set<std::string> field_names;
    field_names.reserve(sd->fields.size());
    for (const auto& f : sd->fields) {
        field_names.insert(f.name);
    }

    const std::string prefix = "[type " + sd->name + " on " + target_desc + "] ";
    for (const auto& inv : sd->invariants) {
        Expr qual = qualify_struct_invariant_expr(inv, receiver, field_names);
        std::string eng = prefix + render_expr_english(qual);
        std::string sexp = encode_expr_sexpr(qual);
        out.push_back(CollectedStructInvariant{
            prefix, std::move(qual), std::move(eng), std::move(sexp)});
    }

    for (const auto& f : sd->fields) {
        Expr field_recv = Expr::make_field_get(receiver.clone(), f.name);
        collect_type_struct_invariants(
            f.type, field_recv, target_desc + "." + f.name, structs_by_name, out, active, depth + 1);
    }

    active.erase(sd);
}

struct ContractZ3Env {
    z3::context& ctx;
    const TelosModule& mod;
    std::unordered_map<std::string, SymParamVal> vars;
    std::unordered_map<std::string, const StructDecl*> structs_by_name;

    ContractZ3Env(z3::context& c,
                  const TelosModule& m,
                  const ImportedSymbolTable* imports = nullptr)
        : ctx(c), mod(m), structs_by_name(build_struct_lookup(m, imports)) {}

    SymParamVal make_param_sym(const std::string& name,
                               const TelosType& ty,
                               z3::expr& domain_cond,
                               uint32_t depth = 0) {
        SymParamVal sv;
        sv.type = ty;
        if (depth > 4) {
            return sv;
        }
        const std::string safe_name = detail::sanitize_ident(name);
        if (is_witness_scalar(ty.kind)) {
            sv.scalar = detail::z3_scalar_const(ctx, safe_name, ty.kind);
            return sv;
        }
        if (is_length_bearing(ty.kind)) {
            if (ty.kind == TypeKind::StackBuf) {
                sv.slice_len = ctx.bv_val(ty.array_len, 64);
            } else {
                const std::string len_name = safe_name + "__len";
                z3::expr len_sym = ctx.bv_const(len_name.c_str(), 64);
                domain_cond = domain_cond && z3::sge(len_sym, ctx.bv_val(0, 64));
                sv.slice_len = std::move(len_sym);
            }
            return sv;
        }
        if ((ty.kind == TypeKind::Ref || ty.kind == TypeKind::MutRef ||
             ty.kind == TypeKind::Own || ty.kind == TypeKind::Box) &&
            ty.elem != nullptr) {
            SymParamVal inner = make_param_sym(name + "_deref", *ty.elem, domain_cond, depth + 1);
            sv.scalar = inner.scalar;
            sv.slice_len = inner.slice_len;
            sv.struct_fields = std::move(inner.struct_fields);
            return sv;
        }
        if (ty.kind == TypeKind::Struct) {
            const auto it = structs_by_name.find(ty.name);
            if (it != structs_by_name.end()) {
                for (const auto& f : it->second->fields) {
                    sv.struct_fields.emplace(
                        f.name,
                        make_param_sym(name + "_" + f.name, f.type, domain_cond, depth + 1));
                }
            }
        }
        return sv;
    }

    SymParamVal eval_expr(const Expr& expr, z3::expr& safe_out, uint32_t depth = 0) const {
        if (depth > kMaxIrDepth) {
            return {};
        }
        return std::visit(
            [&](const auto& node) -> SymParamVal {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Expr::LitBool>) {
                    SymParamVal v;
                    v.type = TelosType{TypeKind::Bool};
                    v.scalar = ctx.bool_val(node.value);
                    return v;
                } else if constexpr (std::is_same_v<T, Expr::LitI32>) {
                    SymParamVal v;
                    v.type = TelosType{TypeKind::I32};
                    v.scalar = ctx.bv_val(static_cast<uint32_t>(node.value), 32);
                    return v;
                } else if constexpr (std::is_same_v<T, Expr::LitI64>) {
                    SymParamVal v;
                    v.type = TelosType{TypeKind::I64};
                    v.scalar = ctx.bv_val(static_cast<uint64_t>(node.value), 64);
                    return v;
                } else if constexpr (std::is_same_v<T, Expr::LitU32>) {
                    SymParamVal v;
                    v.type = TelosType{TypeKind::U32};
                    v.scalar = ctx.bv_val(node.value, 32);
                    return v;
                } else if constexpr (std::is_same_v<T, Expr::LitU64>) {
                    SymParamVal v;
                    v.type = TelosType{TypeKind::U64};
                    v.scalar = ctx.bv_val(node.value, 64);
                    return v;
                } else if constexpr (std::is_same_v<T, Expr::LitF32>) {
                    SymParamVal v;
                    v.type = TelosType{TypeKind::F32};
                    v.scalar = ctx.fpa_val(node.value);
                    return v;
                } else if constexpr (std::is_same_v<T, Expr::LitF64>) {
                    SymParamVal v;
                    v.type = TelosType{TypeKind::F64};
                    v.scalar = ctx.fpa_val(node.value);
                    return v;
                } else if constexpr (std::is_same_v<T, Expr::Var>) {
                    if (const auto it = vars.find(node.name); it != vars.end()) {
                        return it->second;
                    }
                    // Check module globals
                    for (const auto& g : mod.globals) {
                        if (g.name == node.name || g.id == node.name) {
                            return eval_expr(g.init, safe_out, depth + 1);
                        }
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Deref>) {
                    if (!node.operand) {
                        return {};
                    }
                    SymParamVal inner = eval_expr(*node.operand, safe_out, depth + 1);
                    if ((inner.type.kind == TypeKind::Ref || inner.type.kind == TypeKind::MutRef ||
                         inner.type.kind == TypeKind::Own || inner.type.kind == TypeKind::Box) &&
                        inner.type.elem != nullptr) {
                        inner.type = *inner.type.elem;
                    }
                    return inner;
                } else if constexpr (std::is_same_v<T, Expr::FieldGet>) {
                    if (!node.base) {
                        return {};
                    }
                    SymParamVal base = eval_expr(*node.base, safe_out, depth + 1);
                    if (const auto it = base.struct_fields.find(node.field_name);
                        it != base.struct_fields.end()) {
                        return it->second;
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::SliceLen>) {
                    if (!node.slice) {
                        return {};
                    }
                    SymParamVal sv = eval_expr(*node.slice, safe_out, depth + 1);
                    if (sv.slice_len.has_value()) {
                        SymParamVal out;
                        out.type = TelosType{TypeKind::I64};
                        out.scalar = *sv.slice_len;
                        return out;
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::VecLen>) {
                    if (!node.vec) {
                        return {};
                    }
                    SymParamVal sv = eval_expr(*node.vec, safe_out, depth + 1);
                    if (sv.slice_len.has_value()) {
                        SymParamVal out;
                        out.type = TelosType{TypeKind::I64};
                        out.scalar = *sv.slice_len;
                        return out;
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::BufLen>) {
                    if (!node.buf) {
                        return {};
                    }
                    SymParamVal sv = eval_expr(*node.buf, safe_out, depth + 1);
                    if (sv.slice_len.has_value()) {
                        SymParamVal out;
                        out.type = TelosType{TypeKind::I64};
                        out.scalar = *sv.slice_len;
                        return out;
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Cast>) {
                    if (!node.operand) {
                        return {};
                    }
                    SymParamVal op = eval_expr(*node.operand, safe_out, depth + 1);
                    if (!op.scalar.has_value()) {
                        return {};
                    }
                    const TypeKind src_k = op.type.kind;
                    const TypeKind dst_k = node.target_type.kind;
                    if (src_k == dst_k) {
                        return op;
                    }
                    const unsigned src_w = detail::int_bit_width(src_k);
                    const unsigned dst_w = detail::int_bit_width(dst_k);
                    if (src_w > 0 && dst_w > 0) {
                        z3::expr e = *op.scalar;
                        if (dst_w > src_w) {
                            e = detail::is_signed_int(src_k)
                                    ? z3::sext(e, dst_w - src_w)
                                    : z3::zext(e, dst_w - src_w);
                        } else if (dst_w < src_w) {
                            e = e.extract(dst_w - 1, 0);
                        }
                        SymParamVal out;
                        out.type = node.target_type;
                        out.scalar = std::move(e);
                        return out;
                    }
                    return {};
                } else if constexpr (std::is_same_v<T, Expr::Unary>) {
                    if (!node.operand) {
                        return {};
                    }
                    SymParamVal op = eval_expr(*node.operand, safe_out, depth + 1);
                    if (!op.scalar.has_value()) {
                        return {};
                    }
                    const auto res = detail::z3_eval_unary_scalar(
                        ctx, node.op, op.type.kind, *op.scalar, safe_out,
                        /*check_signed_overflow=*/true, /*allow_float_neg=*/true);
                    if (!res.expr.has_value()) {
                        return {};
                    }
                    SymParamVal out;
                    out.type = TelosType{res.kind};
                    out.scalar = *res.expr;
                    return out;
                } else if constexpr (std::is_same_v<T, Expr::Binary>) {
                    if (!node.lhs || !node.rhs) {
                        return {};
                    }
                    if (node.op == BinaryOp::And) {
                        SymParamVal lhs = eval_expr(*node.lhs, safe_out, depth + 1);
                        if (!lhs.scalar.has_value() || lhs.type.kind != TypeKind::Bool) {
                            return {};
                        }
                        z3::expr rhs_safe = ctx.bool_val(true);
                        SymParamVal rhs = eval_expr(*node.rhs, rhs_safe, depth + 1);
                        if (!rhs.scalar.has_value() || rhs.type.kind != TypeKind::Bool) {
                            return {};
                        }
                        safe_out = safe_out && z3::implies(*lhs.scalar, rhs_safe);
                        SymParamVal out;
                        out.type = TelosType{TypeKind::Bool};
                        out.scalar = (*lhs.scalar) && (*rhs.scalar);
                        return out;
                    }
                    if (node.op == BinaryOp::Or) {
                        SymParamVal lhs = eval_expr(*node.lhs, safe_out, depth + 1);
                        if (!lhs.scalar.has_value() || lhs.type.kind != TypeKind::Bool) {
                            return {};
                        }
                        z3::expr rhs_safe = ctx.bool_val(true);
                        SymParamVal rhs = eval_expr(*node.rhs, rhs_safe, depth + 1);
                        if (!rhs.scalar.has_value() || rhs.type.kind != TypeKind::Bool) {
                            return {};
                        }
                        safe_out = safe_out && z3::implies(!(*lhs.scalar), rhs_safe);
                        SymParamVal out;
                        out.type = TelosType{TypeKind::Bool};
                        out.scalar = (*lhs.scalar) || (*rhs.scalar);
                        return out;
                    }

                    SymParamVal lhs = eval_expr(*node.lhs, safe_out, depth + 1);
                    SymParamVal rhs = eval_expr(*node.rhs, safe_out, depth + 1);
                    if (!lhs.scalar.has_value() || !rhs.scalar.has_value()) {
                        return {};
                    }
                    // Handle U8 vs LitI32 literal coercion (Telos encodes u8 literals as LitI32)
                    if (lhs.type.kind == TypeKind::U8 && rhs.type.kind == TypeKind::I32) {
                        if (const auto* lit = std::get_if<Expr::LitI32>(&node.rhs->node);
                            lit != nullptr && lit->value >= 0 && lit->value <= 255) {
                            rhs.type = TelosType{TypeKind::U8};
                            rhs.scalar = ctx.bv_val(static_cast<uint32_t>(lit->value), 8);
                        }
                    } else if (rhs.type.kind == TypeKind::U8 && lhs.type.kind == TypeKind::I32) {
                        if (const auto* lit = std::get_if<Expr::LitI32>(&node.lhs->node);
                            lit != nullptr && lit->value >= 0 && lit->value <= 255) {
                            lhs.type = TelosType{TypeKind::U8};
                            lhs.scalar = ctx.bv_val(static_cast<uint32_t>(lit->value), 8);
                        }
                    }
                    const auto res = detail::z3_eval_binary_scalar(
                        ctx, node.op, lhs.type.kind, rhs.type.kind,
                        *lhs.scalar, *rhs.scalar, safe_out,
                        /*check_signed_overflow=*/true);
                    if (!res.expr.has_value()) {
                        return {};
                    }
                    SymParamVal out;
                    out.type = TelosType{res.kind};
                    out.scalar = *res.expr;
                    return out;
                } else {
                    return {};
                }
            },
            expr.node);
    }
};

struct MinedHints {
    std::unordered_map<std::string, std::vector<int64_t>> signed_consts;
    std::unordered_map<std::string, std::vector<uint64_t>> unsigned_consts;
    std::vector<std::pair<std::string, std::string>> param_pairs;  // e.g. (lo, hi) from lo <= hi
};

std::optional<int64_t> extract_signed_const(const Expr& e) {
    if (const auto* i32 = std::get_if<Expr::LitI32>(&e.node)) {
        return static_cast<int64_t>(i32->value);
    }
    if (const auto* i64 = std::get_if<Expr::LitI64>(&e.node)) {
        return i64->value;
    }
    if (const auto* un = std::get_if<Expr::Unary>(&e.node);
        un != nullptr && un->op == UnaryOp::Neg && un->operand != nullptr) {
        if (const auto* i32 = std::get_if<Expr::LitI32>(&un->operand->node)) {
            return -static_cast<int64_t>(i32->value);
        }
        if (const auto* i64 = std::get_if<Expr::LitI64>(&un->operand->node);
            i64 != nullptr && i64->value != std::numeric_limits<int64_t>::min()) {
            return -i64->value;
        }
    }
    return std::nullopt;
}

std::optional<uint64_t> extract_unsigned_const(const Expr& e) {
    if (const auto* u32 = std::get_if<Expr::LitU32>(&e.node)) {
        return static_cast<uint64_t>(u32->value);
    }
    if (const auto* u64 = std::get_if<Expr::LitU64>(&e.node)) {
        return u64->value;
    }
    if (const auto* i32 = std::get_if<Expr::LitI32>(&e.node); i32 != nullptr && i32->value >= 0) {
        return static_cast<uint64_t>(i32->value);
    }
    return std::nullopt;
}

std::optional<std::string> extract_var_or_len_name(const Expr& e) {
    if (const auto* v = std::get_if<Expr::Var>(&e.node)) {
        return v->name;
    }
    if (const auto* sl = std::get_if<Expr::SliceLen>(&e.node); sl != nullptr && sl->slice != nullptr) {
        if (const auto* v = std::get_if<Expr::Var>(&sl->slice->node)) {
            return v->name;
        }
    }
    if (const auto* vl = std::get_if<Expr::VecLen>(&e.node); vl != nullptr && vl->vec != nullptr) {
        if (const auto* v = std::get_if<Expr::Var>(&vl->vec->node)) {
            return v->name;
        }
    }
    return std::nullopt;
}

void mine_hints_from_expr(const Expr& expr, MinedHints& out, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        return;
    }
    if (const auto* bin = std::get_if<Expr::Binary>(&expr.node)) {
        if (bin->lhs && bin->rhs) {
            const bool is_cmp = (bin->op == BinaryOp::Lt || bin->op == BinaryOp::Lte ||
                                 bin->op == BinaryOp::Gt || bin->op == BinaryOp::Gte ||
                                 bin->op == BinaryOp::Eq || bin->op == BinaryOp::Neq);
            if (is_cmp) {
                const auto lvar = extract_var_or_len_name(*bin->lhs);
                const auto rvar = extract_var_or_len_name(*bin->rhs);
                if (lvar && rvar && *lvar != *rvar) {
                    out.param_pairs.emplace_back(*lvar, *rvar);
                } else if (lvar) {
                    if (auto sc = extract_signed_const(*bin->rhs)) {
                        out.signed_consts[*lvar].push_back(*sc);
                    }
                    if (auto uc = extract_unsigned_const(*bin->rhs)) {
                        out.unsigned_consts[*lvar].push_back(*uc);
                    }
                } else if (rvar) {
                    if (auto sc = extract_signed_const(*bin->lhs)) {
                        out.signed_consts[*rvar].push_back(*sc);
                    }
                    if (auto uc = extract_unsigned_const(*bin->lhs)) {
                        out.unsigned_consts[*rvar].push_back(*uc);
                    }
                }
            }
            mine_hints_from_expr(*bin->lhs, out, depth + 1);
            mine_hints_from_expr(*bin->rhs, out, depth + 1);
        }
    } else if (const auto* un = std::get_if<Expr::Unary>(&expr.node)) {
        if (un->operand) {
            mine_hints_from_expr(*un->operand, out, depth + 1);
        }
    }
}

void mine_hints_from_stmts(const std::vector<Stmt>& stmts, MinedHints& out, uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        return;
    }
    for (const auto& s : stmts) {
        std::visit(
            [&](const auto& node) {
                using T = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<T, Stmt::If>) {
                    mine_hints_from_expr(node.cond, out, depth + 1);
                    mine_hints_from_stmts(node.then_body, out, depth + 1);
                    mine_hints_from_stmts(node.else_body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::While>) {
                    mine_hints_from_expr(node.cond, out, depth + 1);
                    mine_hints_from_stmts(node.body, out, depth + 1);
                } else if constexpr (std::is_same_v<T, Stmt::Match>) {
                    for (const auto& arm : node.arms) {
                        mine_hints_from_stmts(arm.body, out, depth + 1);
                    }
                }
            },
            s.node);
    }
}

std::string format_model_scalar(const z3::model& m, const z3::expr& sym, TypeKind kind) {
    const z3::expr val = m.eval(sym, /*model_completion=*/true);
    switch (kind) {
        case TypeKind::Bool:
            return val.is_true() ? "true" : "false";
        case TypeKind::I32: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return std::to_string(static_cast<int32_t>(static_cast<uint32_t>(u)));
            }
            return val.to_string();
        }
        case TypeKind::I64: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return std::to_string(static_cast<int64_t>(u));
            }
            return val.to_string();
        }
        case TypeKind::U8: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return std::to_string(static_cast<unsigned>(u & 0xFFu));
            }
            return val.to_string();
        }
        case TypeKind::U32: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return std::to_string(static_cast<uint32_t>(u));
            }
            return val.to_string();
        }
        case TypeKind::U64: {
            uint64_t u = 0;
            if (val.is_numeral_u64(u)) {
                return std::to_string(u);
            }
            return val.to_string();
        }
        case TypeKind::F32: {
            if (auto f = detail::z3_fpa_to_f32(val); f.has_value()) {
                return format_float_clean(static_cast<double>(*f));
            }
            return val.to_string();
        }
        case TypeKind::F64: {
            if (auto d = detail::z3_fpa_to_f64(val); d.has_value()) {
                return format_float_clean(*d);
            }
            return val.to_string();
        }
        default:
            return "<value>";
    }
}

struct TrackedParam {
    const ParamDecl* decl = nullptr;
    SymParamVal sym;
};

void collect_blocking_eqs(const z3::model& m,
                          const SymParamVal& sv,
                          z3::expr_vector& eqs,
                          uint32_t depth = 0) {
    if (depth > 4) {
        return;
    }
    if (sv.scalar.has_value()) {
        const z3::expr val = m.eval(*sv.scalar, /*model_completion=*/true);
        eqs.push_back(*sv.scalar == val);
    } else if (sv.slice_len.has_value() && sv.type.kind != TypeKind::StackBuf) {
        const z3::expr val = m.eval(*sv.slice_len, /*model_completion=*/true);
        eqs.push_back(*sv.slice_len == val);
    } else if (!sv.struct_fields.empty()) {
        for (const auto& [_, fv] : sv.struct_fields) {
            collect_blocking_eqs(m, fv, eqs, depth + 1);
        }
    }
}

// Build a blocking clause !(p0 == v0 && p1 == v1 && ...) from a Z3 model.
std::optional<z3::expr> build_blocking_clause(z3::context& ctx,
                                              const z3::model& m,
                                              const std::vector<TrackedParam>& tracked) {
    z3::expr_vector eqs(ctx);
    for (const auto& tp : tracked) {
        collect_blocking_eqs(m, tp.sym, eqs, 0);
    }
    if (eqs.empty()) {
        return std::nullopt;
    }
    return !z3::mk_and(eqs);
}

std::string format_model_symval(const z3::model& m,
                                const SymParamVal& sv,
                                uint32_t depth = 0) {
    if (depth > 4) {
        return "...";
    }
    const TelosType* unwrapped = unwrap_to_struct_type(sv.type);
    const TypeKind eff_kind = unwrapped != nullptr ? unwrapped->kind : sv.type.kind;
    if (sv.scalar.has_value() && is_witness_scalar(eff_kind)) {
        return format_model_scalar(m, *sv.scalar, eff_kind);
    }
    if (sv.slice_len.has_value() && is_length_bearing(eff_kind)) {
        return "<len=" + format_model_scalar(m, *sv.slice_len, TypeKind::I64) + ">";
    }
    if (!sv.struct_fields.empty()) {
        const std::string& sname = (unwrapped != nullptr && !unwrapped->name.empty())
                                       ? unwrapped->name
                                       : sv.type.name;
        std::string s_str = sname + "{ ";
        bool first = true;
        for (const auto& [fname, fv] : sv.struct_fields) {
            if (!first) {
                s_str += ", ";
            }
            first = false;
            s_str += fname + ": " + format_model_symval(m, fv, depth + 1);
        }
        s_str += " }";
        return s_str;
    }
    return "<" + type_to_string(sv.type) + ">";
}

ConcreteWitnessExample extract_example_from_model(const z3::model& m,
                                                  const std::vector<TrackedParam>& tracked,
                                                  std::string kind,
                                                  std::string violated_clause = {}) {
    ConcreteWitnessExample ex;
    ex.kind = std::move(kind);
    ex.violated_clause = std::move(violated_clause);

    bool all_scalar_exprs = true;
    std::vector<Expr> scalar_exprs;
    scalar_exprs.reserve(tracked.size());

    std::string args_str;
    for (size_t i = 0; i < tracked.size(); ++i) {
        const auto& tp = tracked[i];
        const std::string& pname = tp.decl->name;
        std::string val_str;

        if (is_witness_scalar(tp.decl->type.kind) && tp.sym.scalar.has_value()) {
            val_str = format_model_scalar(m, *tp.sym.scalar, tp.decl->type.kind);
            if (auto expr_opt = detail::z3_model_to_scalar_expr(m, *tp.sym.scalar, tp.decl->type.kind)) {
                scalar_exprs.push_back(std::move(*expr_opt));
            } else {
                all_scalar_exprs = false;
            }
            ex.args.emplace_back(pname, val_str);
            if (!args_str.empty()) {
                args_str += ", ";
            }
            args_str += pname + " = " + val_str;
        } else if (is_length_bearing(tp.decl->type.kind) && tp.sym.slice_len.has_value()) {
            all_scalar_exprs = false;
            const std::string len_str = format_model_scalar(m, *tp.sym.slice_len, TypeKind::I64);
            ex.args.emplace_back(pname + ".len", len_str);
            if (!args_str.empty()) {
                args_str += ", ";
            }
            args_str += pname + ".len = " + len_str;
        } else if (!tp.sym.struct_fields.empty()) {
            all_scalar_exprs = false;
            const std::string s_str = format_model_symval(m, tp.sym, 0);
            ex.args.emplace_back(pname, s_str);
            if (!args_str.empty()) {
                args_str += ", ";
            }
            args_str += pname + " = " + s_str;
        } else {
            all_scalar_exprs = false;
            ex.args.emplace_back(pname, "<" + type_to_string(tp.decl->type) + ">");
            if (!args_str.empty()) {
                args_str += ", ";
            }
            args_str += pname + " = <" + type_to_string(tp.decl->type) + ">";
        }
    }

    if (all_scalar_exprs && scalar_exprs.size() == tracked.size()) {
        ex.arg_exprs = std::move(scalar_exprs);
    }

    if (args_str.empty()) {
        args_str = "()";
    }
    if (!ex.violated_clause.empty()) {
        ex.summary = args_str + " (rejected: violates " + ex.violated_clause + ")";
    } else {
        ex.summary = args_str;
    }
    return ex;
}

void add_small_range_for_symval(z3::context& ctx,
                                const SymParamVal& sv,
                                int64_t lo_signed,
                                int64_t hi_signed,
                                uint64_t lo_unsigned,
                                uint64_t hi_unsigned,
                                z3::expr_vector& cs,
                                uint32_t depth = 0) {
    if (depth > 4) {
        return;
    }
    const TelosType* unwrapped = unwrap_to_struct_type(sv.type);
    const TypeKind k = unwrapped != nullptr ? unwrapped->kind : sv.type.kind;
    if (sv.scalar.has_value()) {
        if (k == TypeKind::I32) {
            const int32_t lo = static_cast<int32_t>(
                std::clamp<int64_t>(lo_signed, std::numeric_limits<int32_t>::min(),
                                    std::numeric_limits<int32_t>::max()));
            const int32_t hi = static_cast<int32_t>(
                std::clamp<int64_t>(hi_signed, std::numeric_limits<int32_t>::min(),
                                    std::numeric_limits<int32_t>::max()));
            cs.push_back(z3::sge(*sv.scalar, ctx.bv_val(static_cast<uint32_t>(lo), 32)));
            cs.push_back(z3::sle(*sv.scalar, ctx.bv_val(static_cast<uint32_t>(hi), 32)));
        } else if (k == TypeKind::I64) {
            cs.push_back(z3::sge(*sv.scalar, ctx.bv_val(static_cast<uint64_t>(lo_signed), 64)));
            cs.push_back(z3::sle(*sv.scalar, ctx.bv_val(static_cast<uint64_t>(hi_signed), 64)));
        } else if (k == TypeKind::U8) {
            const uint32_t lo = static_cast<uint32_t>(std::min<uint64_t>(lo_unsigned, 255u));
            const uint32_t hi = static_cast<uint32_t>(std::min<uint64_t>(hi_unsigned, 255u));
            cs.push_back(z3::uge(*sv.scalar, ctx.bv_val(lo, 8)));
            cs.push_back(z3::ule(*sv.scalar, ctx.bv_val(hi, 8)));
        } else if (k == TypeKind::U32) {
            const uint32_t lo = static_cast<uint32_t>(
                std::min<uint64_t>(lo_unsigned, std::numeric_limits<uint32_t>::max()));
            const uint32_t hi = static_cast<uint32_t>(
                std::min<uint64_t>(hi_unsigned, std::numeric_limits<uint32_t>::max()));
            cs.push_back(z3::uge(*sv.scalar, ctx.bv_val(lo, 32)));
            cs.push_back(z3::ule(*sv.scalar, ctx.bv_val(hi, 32)));
        } else if (k == TypeKind::U64) {
            cs.push_back(z3::uge(*sv.scalar, ctx.bv_val(lo_unsigned, 64)));
            cs.push_back(z3::ule(*sv.scalar, ctx.bv_val(hi_unsigned, 64)));
        }
    } else if (sv.slice_len.has_value() && k != TypeKind::StackBuf) {
        const int64_t lo = std::max<int64_t>(0, lo_signed);
        const int64_t hi = std::max<int64_t>(lo, std::min<int64_t>(hi_signed, 64));
        cs.push_back(z3::sge(*sv.slice_len, ctx.bv_val(static_cast<uint64_t>(lo), 64)));
        cs.push_back(z3::sle(*sv.slice_len, ctx.bv_val(static_cast<uint64_t>(hi), 64)));
    } else if (!sv.struct_fields.empty()) {
        for (const auto& [_, fv] : sv.struct_fields) {
            add_small_range_for_symval(
                ctx, fv, lo_signed, hi_signed, lo_unsigned, hi_unsigned, cs, depth + 1);
        }
    }
}

z3::expr make_small_range_constraint(z3::context& ctx,
                                     const std::vector<TrackedParam>& tracked,
                                     int64_t lo_signed,
                                     int64_t hi_signed,
                                     uint64_t lo_unsigned,
                                     uint64_t hi_unsigned) {
    z3::expr_vector cs(ctx);
    for (const auto& tp : tracked) {
        add_small_range_for_symval(
            ctx, tp.sym, lo_signed, hi_signed, lo_unsigned, hi_unsigned, cs, 0);
    }
    return cs.empty() ? ctx.bool_val(true) : z3::mk_and(cs);
}

// Flatten top-level `and` conjuncts so near-miss synthesis can target each atomic requirement.
struct AtomicClause {
    const Expr* expr = nullptr;
    std::string english;
};

void flatten_and_clauses(const Expr& expr,
                         std::vector<AtomicClause>& out,
                         const std::string& label_prefix = {},
                         uint32_t depth = 0) {
    if (depth > kMaxIrDepth) {
        out.push_back(AtomicClause{&expr, label_prefix + render_expr_english(expr)});
        return;
    }
    if (const auto* bin = std::get_if<Expr::Binary>(&expr.node);
        bin != nullptr && bin->op == BinaryOp::And && bin->lhs != nullptr && bin->rhs != nullptr) {
        flatten_and_clauses(*bin->lhs, out, label_prefix, depth + 1);
        flatten_and_clauses(*bin->rhs, out, label_prefix, depth + 1);
        return;
    }
    out.push_back(AtomicClause{&expr, label_prefix + render_expr_english(expr)});
}

// Build a near-miss hint right outside a comparison boundary (e.g. for `x >= 0`, prefer `x == -1`;
// for `lo <= hi`, prefer `lo == hi + 1`).
std::optional<z3::expr> build_near_miss_hint(const ContractZ3Env& env, const Expr& clause) {
    const auto* bin = std::get_if<Expr::Binary>(&clause.node);
    if (bin == nullptr || bin->lhs == nullptr || bin->rhs == nullptr) {
        return std::nullopt;
    }
    z3::expr dummy_safe = env.ctx.bool_val(true);
    SymParamVal lhs = env.eval_expr(*bin->lhs, dummy_safe);
    SymParamVal rhs = env.eval_expr(*bin->rhs, dummy_safe);
    if (!lhs.scalar.has_value() || !rhs.scalar.has_value()) {
        return std::nullopt;
    }
    if (lhs.type.kind == TypeKind::U8 && rhs.type.kind == TypeKind::I32) {
        if (const auto* lit = std::get_if<Expr::LitI32>(&bin->rhs->node);
            lit != nullptr && lit->value >= 0 && lit->value <= 255) {
            rhs.type = TelosType{TypeKind::U8};
            rhs.scalar = env.ctx.bv_val(static_cast<uint32_t>(lit->value), 8);
        }
    } else if (rhs.type.kind == TypeKind::U8 && lhs.type.kind == TypeKind::I32) {
        if (const auto* lit = std::get_if<Expr::LitI32>(&bin->lhs->node);
            lit != nullptr && lit->value >= 0 && lit->value <= 255) {
            lhs.type = TelosType{TypeKind::U8};
            lhs.scalar = env.ctx.bv_val(static_cast<uint32_t>(lit->value), 8);
        }
    }
    if (lhs.type.kind != rhs.type.kind) {
        return std::nullopt;
    }
    const unsigned w = detail::int_bit_width(lhs.type.kind);
    if (w == 0) {
        return std::nullopt;
    }
    const z3::expr one = env.ctx.bv_val(1u, w);
    const z3::expr& a = *lhs.scalar;
    const z3::expr& b = *rhs.scalar;
    const bool is_signed = detail::is_signed_int(lhs.type.kind);

    switch (bin->op) {
        case BinaryOp::Gte:
            // Violate a >= b with a == b - 1 (no underflow)
            if (is_signed) {
                return z3::bvsub_no_underflow(b, one, true) && (a == (b - one));
            }
            return z3::ugt(b, env.ctx.bv_val(0u, w)) && (a == (b - one));
        case BinaryOp::Gt:
            // Violate a > b with a == b
            return a == b;
        case BinaryOp::Lte:
            // Violate a <= b with a == b + 1 (no overflow)
            if (is_signed) {
                return z3::bvadd_no_overflow(b, one, true) && (a == (b + one));
            }
            return z3::bvadd_no_overflow(b, one, false) && (a == (b + one));
        case BinaryOp::Lt:
            // Violate a < b with a == b
            return a == b;
        case BinaryOp::Neq:
            // Violate a != b with a == b
            return a == b;
        case BinaryOp::Eq:
            // Violate a == b with a == b + 1
            if (is_signed) {
                return z3::bvadd_no_overflow(b, one, true) && (a == (b + one));
            }
            return z3::bvadd_no_overflow(b, one, false) && (a == (b + one));
        default:
            return std::nullopt;
    }
}

void synthesize_witnesses_and_grade(
    const TelosModule& mod,
    const FuncDecl& fn,
    const ContractExplainOptions& opts,
    const ImportedSymbolTable* imports,
    const std::vector<CollectedStructInvariant>& param_struct_invs,
    const std::vector<CollectedStructInvariant>& ret_struct_invs,
    FunctionContractExplanation& out) {
    z3::context ctx;
    ContractZ3Env env(ctx, mod, imports);
    z3::expr domain_cond = ctx.bool_val(true);

    std::vector<TrackedParam> tracked;
    tracked.reserve(fn.params.size());
    bool has_any_representable_param = false;
    for (const auto& p : fn.params) {
        SymParamVal sv = env.make_param_sym(p.name, p.type, domain_cond);
        if (sv.scalar.has_value() || sv.slice_len.has_value() || !sv.struct_fields.empty()) {
            has_any_representable_param = true;
        }
        env.vars.emplace(p.name, sv);
        tracked.push_back(TrackedParam{&p, std::move(sv)});
    }

    // Encode all explicit requires clauses AND refined struct parameter invariants
    const size_t total_req_count = fn.requires_exprs.size() + param_struct_invs.size();
    std::vector<std::optional<z3::expr>> req_z3;
    std::vector<z3::expr> req_safe;
    req_z3.reserve(total_req_count);
    req_safe.reserve(total_req_count);
    bool all_requires_encoded = true;

    auto encode_req_expr = [&](const Expr& req) {
        z3::expr safe = ctx.bool_val(true);
        SymParamVal rv = env.eval_expr(req, safe);
        if (rv.scalar.has_value() && rv.type.kind == TypeKind::Bool) {
            req_z3.push_back(*rv.scalar);
            req_safe.push_back(std::move(safe));
        } else {
            req_z3.push_back(std::nullopt);
            req_safe.push_back(ctx.bool_val(true));
            all_requires_encoded = false;
        }
    };
    for (const auto& req : fn.requires_exprs) {
        encode_req_expr(req);
    }
    for (const auto& sinv : param_struct_invs) {
        encode_req_expr(sinv.qualified_expr);
    }

    z3::solver solver(ctx);
    z3::params zp(ctx);
    zp.set("timeout", opts.smt_timeout_ms);
    solver.set(zp);

    solver.add(domain_cond);
    for (size_t i = 0; i < req_z3.size(); ++i) {
        if (req_z3[i].has_value()) {
            solver.add(*req_z3[i]);
            solver.add(req_safe[i]);
        }
    }

    // 1. Check satisfiability of effective preconditions (Vacuous detection)
    const z3::check_result base_check = solver.check();
    if (total_req_count > 0 && all_requires_encoded && base_check == z3::unsat) {
        out.strength = ContractStrength::Vacuous;
        out.strength_reason =
            "Preconditions (requires / struct invariants) are unsatisfiable; function can never be validly called";
        return;
    }

    // 2. Synthesize diverse valid examples
    if (base_check == z3::sat && opts.max_valid_examples > 0) {
        if (fn.params.empty()) {
            ConcreteWitnessExample ex;
            ex.kind = "typical";
            ex.summary = "()";
            out.valid_examples.push_back(std::move(ex));
        } else if (has_any_representable_param) {
            MinedHints hints;
            for (const auto& req : fn.requires_exprs) {
                mine_hints_from_expr(req, hints);
            }
            for (const auto& sinv : param_struct_invs) {
                mine_hints_from_expr(sinv.qualified_expr, hints);
            }
            for (const auto& ens : fn.ensures_exprs) {
                mine_hints_from_expr(ens, hints);
            }
            mine_hints_from_stmts(fn.body, hints);

            auto try_solve_with = [&](const z3::expr& pref, const std::string& kind) -> bool {
                if (out.valid_examples.size() >= opts.max_valid_examples) {
                    return false;
                }
                solver.push();
                solver.add(pref);
                const z3::check_result cr = solver.check();
                if (cr == z3::sat) {
                    const z3::model m = solver.get_model();
                    out.valid_examples.push_back(extract_example_from_model(m, tracked, kind));
                    solver.pop();
                    if (auto blk = build_blocking_clause(ctx, m, tracked)) {
                        solver.add(*blk);
                    }
                    return true;
                }
                solver.pop();
                return false;
            };

            const z3::expr small_pos = make_small_range_constraint(ctx, tracked, 1, 50, 1, 50);
            const z3::expr small_sym = make_small_range_constraint(ctx, tracked, -50, 50, 0, 50);
            const z3::expr med_sym = make_small_range_constraint(ctx, tracked, -1000, 1000, 0, 1000);

            // Distinctness preference for same-typed scalar params so typical isn't all 1,1,1
            z3::expr_vector distinct_cs(ctx);
            for (size_t i = 0; i < tracked.size(); ++i) {
                for (size_t j = i + 1; j < tracked.size(); ++j) {
                    if (tracked[i].sym.scalar.has_value() && tracked[j].sym.scalar.has_value() &&
                        tracked[i].decl->type.kind == tracked[j].decl->type.kind &&
                        detail::int_bit_width(tracked[i].decl->type.kind) > 0) {
                        distinct_cs.push_back(*tracked[i].sym.scalar != *tracked[j].sym.scalar);
                    }
                }
            }
            const z3::expr prefer_distinct =
                distinct_cs.empty() ? ctx.bool_val(true) : z3::mk_and(distinct_cs);

            // Strategy 1: "typical"
            if (!try_solve_with(small_pos && prefer_distinct, "typical")) {
                if (!try_solve_with(small_pos, "typical")) {
                    if (!try_solve_with(small_sym && prefer_distinct, "typical")) {
                        if (!try_solve_with(small_sym, "typical")) {
                            if (!try_solve_with(med_sym, "typical")) {
                                try_solve_with(ctx.bool_val(true), "typical");
                            }
                        }
                    }
                }
            }

            // Strategy 2: "zero_boundary" (at least one param == 0 / false / empty)
            {
                z3::expr_vector zero_disj(ctx);
                for (const auto& tp : tracked) {
                    if (tp.sym.scalar.has_value()) {
                        const TypeKind k = tp.decl->type.kind;
                        if (k == TypeKind::Bool) {
                            zero_disj.push_back(!(*tp.sym.scalar));
                        } else if (const unsigned w = detail::int_bit_width(k); w > 0) {
                            zero_disj.push_back(*tp.sym.scalar == ctx.bv_val(0u, w));
                        }
                    } else if (tp.sym.slice_len.has_value() && tp.decl->type.kind != TypeKind::StackBuf) {
                        zero_disj.push_back(*tp.sym.slice_len == ctx.bv_val(0u, 64));
                    }
                }
                if (!zero_disj.empty()) {
                    const z3::expr any_zero = z3::mk_or(zero_disj);
                    if (!try_solve_with(any_zero && small_sym, "zero_boundary")) {
                        try_solve_with(any_zero, "zero_boundary");
                    }
                }
            }

            // Strategy 3: "min_boundary" (mined constant or negative value or param equality)
            {
                bool got_min = false;
                // First try hitting a mined constant
                for (const auto& tp : tracked) {
                    if (got_min) {
                        break;
                    }
                    const auto it = hints.signed_consts.find(tp.decl->name);
                    if (it != hints.signed_consts.end() && tp.sym.scalar.has_value()) {
                        const unsigned w = detail::int_bit_width(tp.decl->type.kind);
                        if (w > 0 && detail::is_signed_int(tp.decl->type.kind)) {
                            for (int64_t c : it->second) {
                                const z3::expr eq =
                                    (*tp.sym.scalar == ctx.bv_val(static_cast<uint64_t>(c), w));
                                if (try_solve_with(eq && small_sym, "min_boundary") ||
                                    try_solve_with(eq, "min_boundary")) {
                                    got_min = true;
                                    break;
                                }
                            }
                        }
                    }
                    if (!got_min) {
                        const auto uit = hints.unsigned_consts.find(tp.decl->name);
                        if (uit != hints.unsigned_consts.end() && tp.sym.scalar.has_value()) {
                            const unsigned w = detail::int_bit_width(tp.decl->type.kind);
                            if (w > 0 && detail::is_unsigned_int(tp.decl->type.kind)) {
                                for (uint64_t c : uit->second) {
                                    const z3::expr eq = (*tp.sym.scalar == ctx.bv_val(c, w));
                                    if (try_solve_with(eq && small_sym, "min_boundary") ||
                                        try_solve_with(eq, "min_boundary")) {
                                        got_min = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                // Next try negative values for signed params
                if (!got_min) {
                    z3::expr_vector neg_disj(ctx);
                    for (const auto& tp : tracked) {
                        if (tp.sym.scalar.has_value() && detail::is_signed_int(tp.decl->type.kind)) {
                            const unsigned w = detail::int_bit_width(tp.decl->type.kind);
                            neg_disj.push_back(z3::slt(*tp.sym.scalar, ctx.bv_val(0u, w)));
                        }
                    }
                    if (!neg_disj.empty()) {
                        const z3::expr any_neg = z3::mk_or(neg_disj);
                        got_min = try_solve_with(any_neg && small_sym, "min_boundary") ||
                                  try_solve_with(any_neg, "min_boundary");
                    }
                }
                // Next try param equality boundary (e.g. lo == hi)
                if (!got_min) {
                    for (const auto& [a_name, b_name] : hints.param_pairs) {
                        const auto ita = env.vars.find(a_name);
                        const auto itb = env.vars.find(b_name);
                        if (ita != env.vars.end() && itb != env.vars.end() &&
                            ita->second.scalar.has_value() && itb->second.scalar.has_value() &&
                            ita->second.type.kind == itb->second.type.kind) {
                            const z3::expr eq = (*ita->second.scalar == *itb->second.scalar);
                            if (try_solve_with(eq && small_sym, "min_boundary") ||
                                try_solve_with(eq, "min_boundary")) {
                                got_min = true;
                                break;
                            }
                        }
                    }
                }
            }

            // Strategy 4: "max_boundary" (mined constant - 1, or larger values)
            {
                bool got_max = false;
                for (const auto& tp : tracked) {
                    if (got_max) {
                        break;
                    }
                    const auto it = hints.signed_consts.find(tp.decl->name);
                    if (it != hints.signed_consts.end() && tp.sym.scalar.has_value()) {
                        const unsigned w = detail::int_bit_width(tp.decl->type.kind);
                        if (w > 0 && detail::is_signed_int(tp.decl->type.kind)) {
                            for (int64_t c : it->second) {
                                if (c > std::numeric_limits<int64_t>::min()) {
                                    const z3::expr eq =
                                        (*tp.sym.scalar ==
                                         ctx.bv_val(static_cast<uint64_t>(c - 1), w));
                                    if (try_solve_with(eq && small_sym, "max_boundary") ||
                                        try_solve_with(eq, "max_boundary")) {
                                        got_max = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                if (!got_max) {
                    const z3::expr larger = make_small_range_constraint(ctx, tracked, 10, 200, 10, 200);
                    if (!try_solve_with(larger && prefer_distinct, "max_boundary")) {
                        if (!try_solve_with(larger, "max_boundary")) {
                            try_solve_with(med_sym, "max_boundary");
                        }
                    }
                }
            }

            // Strategy 5+: "diverse" up to max_valid_examples
            while (out.valid_examples.size() < opts.max_valid_examples) {
                if (try_solve_with(small_sym && prefer_distinct, "diverse")) {
                    continue;
                }
                if (try_solve_with(small_sym, "diverse")) {
                    continue;
                }
                if (try_solve_with(med_sym, "diverse")) {
                    continue;
                }
                if (!try_solve_with(ctx.bool_val(true), "diverse")) {
                    break;
                }
            }
        }
    }

    // 3. Synthesize near-miss rejected examples for explicit requires & struct invariant clauses
    if (total_req_count > 0 && opts.max_rejected_examples > 0 && has_any_representable_param) {
        std::vector<AtomicClause> atomic_clauses;
        for (const auto& req : fn.requires_exprs) {
            flatten_and_clauses(req, atomic_clauses);
        }
        for (const auto& sinv : param_struct_invs) {
            flatten_and_clauses(sinv.qualified_expr, atomic_clauses, sinv.prefix);
        }

        std::vector<std::optional<z3::expr>> atom_z3;
        std::vector<z3::expr> atom_safe;
        atom_z3.reserve(atomic_clauses.size());
        atom_safe.reserve(atomic_clauses.size());
        for (const auto& ac : atomic_clauses) {
            z3::expr safe = ctx.bool_val(true);
            SymParamVal v = env.eval_expr(*ac.expr, safe);
            if (v.scalar.has_value() && v.type.kind == TypeKind::Bool) {
                atom_z3.push_back(*v.scalar);
                atom_safe.push_back(std::move(safe));
            } else {
                atom_z3.push_back(std::nullopt);
                atom_safe.push_back(ctx.bool_val(true));
            }
        }

        z3::expr_vector rej_blocking(ctx);
        const z3::expr small_sym = make_small_range_constraint(ctx, tracked, -50, 50, 0, 50);

        for (size_t i = 0; i < atomic_clauses.size() &&
                           out.rejected_examples.size() < opts.max_rejected_examples;
             ++i) {
            if (!atom_z3[i].has_value()) {
                continue;
            }

            z3::expr other_clauses = ctx.bool_val(true);
            for (size_t j = 0; j < atomic_clauses.size(); ++j) {
                if (j != i && atom_z3[j].has_value()) {
                    other_clauses = other_clauses && (*atom_z3[j]) && atom_safe[j];
                }
            }

            const z3::expr neg_i = (!(*atom_z3[i])) && atom_safe[i];
            const auto hint = build_near_miss_hint(env, *atomic_clauses[i].expr);

            auto try_rejected = [&](const z3::expr& extra) -> bool {
                z3::solver rs(ctx);
                rs.set(zp);
                rs.add(domain_cond);
                rs.add(neg_i);
                rs.add(extra);
                for (unsigned k = 0; k < rej_blocking.size(); ++k) {
                    rs.add(rej_blocking[k]);
                }
                if (rs.check() == z3::sat) {
                    const z3::model m = rs.get_model();
                    out.rejected_examples.push_back(extract_example_from_model(
                        m, tracked, "near_miss_rejected", atomic_clauses[i].english));
                    if (auto blk = build_blocking_clause(ctx, m, tracked)) {
                        rej_blocking.push_back(*blk);
                    }
                    return true;
                }
                return false;
            };

            bool found = false;
            if (hint.has_value()) {
                found = try_rejected(other_clauses && (*hint) && small_sym) ||
                        try_rejected(other_clauses && (*hint));
            }
            if (!found) {
                found = try_rejected(other_clauses && small_sym) ||
                        try_rejected(other_clauses);
            }
            if (!found && hint.has_value()) {
                found = try_rejected((*hint) && small_sym) ||
                        try_rejected(*hint);
            }
            if (!found) {
                try_rejected(small_sym) || try_rejected(ctx.bool_val(true));
            }
        }
    }

    // 4. Initial strength grading
    if (fn.ensures_exprs.empty()) {
        if (!ret_struct_invs.empty()) {
            out.strength = ContractStrength::Strong;
            out.strength_reason =
                "Verified refined return type invariant(s) (run Audit Spec Strength for mutation check)";
            return;
        }
        out.strength = ContractStrength::Unconstrained;
        out.strength_reason =
            "No postcondition (ensures) declared; only type, borrow, and safety properties are proved";
        return;
    }

    // Check for tautological ensures (holds for ANY unconstrained return value)
    if (all_requires_encoded && is_witness_scalar(fn.ret_type.kind)) {
        ContractZ3Env ens_env = env;
        z3::expr ret_domain = ctx.bool_val(true);
        SymParamVal fresh_ret = ens_env.make_param_sym("__fresh_result", fn.ret_type, ret_domain);
        if (fresh_ret.scalar.has_value()) {
            ens_env.vars.emplace("result", fresh_ret);
            z3::expr_vector ens_conj(ctx);
            bool all_ens_encoded = true;
            for (const auto& ens : fn.ensures_exprs) {
                z3::expr safe = ctx.bool_val(true);
                SymParamVal ev = ens_env.eval_expr(ens, safe);
                if (ev.scalar.has_value() && ev.type.kind == TypeKind::Bool) {
                    ens_conj.push_back(*ev.scalar);
                } else {
                    all_ens_encoded = false;
                    break;
                }
            }
            if (all_ens_encoded && !ens_conj.empty()) {
                z3::solver ts(ctx);
                ts.set(zp);
                ts.add(domain_cond);
                ts.add(ret_domain);
                for (size_t i = 0; i < req_z3.size(); ++i) {
                    if (req_z3[i].has_value()) {
                        ts.add(*req_z3[i]);
                        ts.add(req_safe[i]);
                    }
                }
                ts.add(!z3::mk_and(ens_conj));
                if (ts.check() == z3::unsat) {
                    out.strength = ContractStrength::Tautological;
                    out.strength_reason =
                        "Postcondition (ensures) is tautological and holds for any return value";
                    return;
                }
            }
        }
    }

    out.strength = ContractStrength::Strong;
    out.strength_reason =
        "Verified non-tautological postconditions (run Audit Spec Strength for mutation check)";
}

}  // namespace

std::string render_expr_english(const Expr& expr) {
    return render_expr_impl(expr, 0, 0);
}

ContractExplanationReport explain_module_contracts_static(const VerifiedTelosModule& verified,
                                                          const ContractExplainOptions& opts,
                                                          const ImportedSymbolTable* imports) {
    ContractExplanationReport report;
    const TelosModule& mod = verified.module();
    report.ok = true;
    report.workspace_or_module = mod.module_name;

    const auto structs_by_name = build_struct_lookup(mod, imports);

    bool has_public = false;
    for (const auto& fn : mod.functions) {
        if (fn_is_public(fn)) {
            has_public = true;
            break;
        }
    }

    for (const auto& fn : mod.functions) {
        const bool is_pub = fn_is_public(fn);
        if (!opts.fn_filter.empty()) {
            if (fn.name != opts.fn_filter && fn.id != opts.fn_filter) {
                continue;
            }
        } else {
            if (!opts.include_private && has_public && !is_pub) {
                continue;
            }
        }

        FunctionContractExplanation fexp;
        fexp.module_name = mod.module_name;
        fexp.fn_id = fn.id;
        fexp.fn_name = fn.name;
        fexp.signature_display = build_signature_display(fn);
        fexp.is_public = is_pub;
        fexp.export_c = fn.export_c;

        // Collect Flux-style struct refinement invariants from parameters & return type
        std::vector<CollectedStructInvariant> param_struct_invs;
        for (const auto& p : fn.params) {
            std::unordered_set<const StructDecl*> active;
            collect_type_struct_invariants(
                p.type, Expr::make_var(p.name), "param " + p.name, structs_by_name,
                param_struct_invs, active, 0);
        }
        std::vector<CollectedStructInvariant> ret_struct_invs;
        {
            std::unordered_set<const StructDecl*> active;
            collect_type_struct_invariants(
                fn.ret_type, Expr::make_var("result"), "return value", structs_by_name,
                ret_struct_invs, active, 0);
        }

        fexp.requires_english.reserve(fn.requires_exprs.size() + param_struct_invs.size());
        fexp.requires_sexpr.reserve(fn.requires_exprs.size() + param_struct_invs.size());
        for (const auto& req : fn.requires_exprs) {
            fexp.requires_english.push_back(render_expr_english(req));
            fexp.requires_sexpr.push_back(encode_expr_sexpr(req));
        }
        for (const auto& sinv : param_struct_invs) {
            fexp.requires_english.push_back(sinv.english);
            fexp.requires_sexpr.push_back(sinv.sexpr);
        }

        fexp.ensures_english.reserve(fn.ensures_exprs.size() + ret_struct_invs.size());
        fexp.ensures_sexpr.reserve(fn.ensures_exprs.size() + ret_struct_invs.size());
        for (const auto& ens : fn.ensures_exprs) {
            fexp.ensures_english.push_back(render_expr_english(ens));
            fexp.ensures_sexpr.push_back(encode_expr_sexpr(ens));
        }
        for (const auto& sinv : ret_struct_invs) {
            fexp.ensures_english.push_back(sinv.english);
            fexp.ensures_sexpr.push_back(sinv.sexpr);
        }

        classify_effects(fn.effects, fexp.allowed_effects, fexp.forbidden_effects);

        size_t loop_idx = 0;
        collect_loop_summaries_block(fn.body, loop_idx, fexp.loop_summaries);
        if (fn.decreases_expr.has_value()) {
            fexp.loop_summaries.push_back(
                "Recursive termination measure: decreasing " +
                render_expr_english(*fn.decreases_expr));
        }

        collect_security_notes(fn, fexp.security_notes);
        synthesize_witnesses_and_grade(
            mod, fn, opts, imports, param_struct_invs, ret_struct_invs, fexp);

        report.functions.push_back(std::move(fexp));
    }

    return report;
}

nlohmann::json contract_explanation_to_json(const ContractExplanationReport& report) {
    nlohmann::json j;
    j["ok"] = report.ok;
    j["workspace_or_module"] = report.workspace_or_module;
    j["error"] = report.error;

    nlohmann::json fns = nlohmann::json::array();
    for (const auto& fn : report.functions) {
        nlohmann::json fj;
        fj["module_name"] = fn.module_name;
        fj["fn_id"] = fn.fn_id;
        fj["fn_name"] = fn.fn_name;
        fj["signature_display"] = fn.signature_display;
        fj["is_public"] = fn.is_public;
        fj["export_c"] = fn.export_c;
        fj["strength"] = std::string(contract_strength_name(fn.strength));
        fj["strength_reason"] = fn.strength_reason;
        fj["requires_english"] = fn.requires_english;
        fj["requires_sexpr"] = fn.requires_sexpr;
        fj["ensures_english"] = fn.ensures_english;
        fj["ensures_sexpr"] = fn.ensures_sexpr;
        fj["allowed_effects"] = fn.allowed_effects;
        fj["forbidden_effects"] = fn.forbidden_effects;
        fj["loop_summaries"] = fn.loop_summaries;
        fj["security_notes"] = fn.security_notes;

        auto encode_example = [](const ConcreteWitnessExample& ex) {
            nlohmann::json ej;
            ej["kind"] = ex.kind;
            ej["summary"] = ex.summary;
            nlohmann::json args_arr = nlohmann::json::array();
            for (const auto& [k, v] : ex.args) {
                args_arr.push_back(nlohmann::json{{"name", k}, {"value", v}});
            }
            ej["args"] = std::move(args_arr);
            ej["evaluated_jit"] = ex.evaluated_jit;
            ej["observed_output"] = ex.observed_output;
            ej["violated_clause"] = ex.violated_clause;
            return ej;
        };

        nlohmann::json valid_arr = nlohmann::json::array();
        for (const auto& ex : fn.valid_examples) {
            valid_arr.push_back(encode_example(ex));
        }
        fj["valid_examples"] = std::move(valid_arr);

        nlohmann::json rej_arr = nlohmann::json::array();
        for (const auto& ex : fn.rejected_examples) {
            rej_arr.push_back(encode_example(ex));
        }
        fj["rejected_examples"] = std::move(rej_arr);

        fj["mutations_audited"] = fn.mutations_audited;
        fj["total_mutants"] = fn.total_mutants;
        fj["killed_by_contract"] = fn.killed_by_contract;
        fj["killed_by_test"] = fn.killed_by_test;

        nlohmann::json amb_arr = nlohmann::json::array();
        for (const auto& q : fn.ambiguity_questions) {
            amb_arr.push_back(nlohmann::json{
                {"mutant_id", q.mutant_id},
                {"json_path", q.json_path},
                {"operator_name", q.operator_name},
                {"original_sexpr", q.original_sexpr},
                {"mutated_sexpr", q.mutated_sexpr},
                {"distinguishing_args_json", q.distinguishing_args_json},
                {"current_output", q.current_output},
                {"mutant_output", q.mutant_output},
                {"question_text", q.question_text},
                {"suggested_test_sexpr", q.suggested_test_sexpr},
            });
        }
        fj["ambiguity_questions"] = std::move(amb_arr);

        fns.push_back(std::move(fj));
    }
    j["functions"] = std::move(fns);
    return j;
}

std::string contract_explanation_to_markdown(const ContractExplanationReport& report) {
    std::ostringstream os;
    os << "# Contract Explanation: " << report.workspace_or_module << "\n\n";
    if (!report.ok) {
        os << "> **Error:** " << report.error << "\n\n";
        return os.str();
    }
    if (report.functions.empty()) {
        os << "_No matching functions found._\n";
        return os.str();
    }

    for (const auto& fn : report.functions) {
        os << "## `" << fn.signature_display << "`\n\n";
        std::string badge(contract_strength_name(fn.strength));
        std::transform(badge.begin(), badge.end(), badge.begin(),
                       [](unsigned char c) { return static_cast<char>(std::toupper(c)); });
        os << "- **Module:** `" << fn.module_name << "` | **ID:** `" << fn.fn_id << "` | **Visibility:** "
           << (fn.is_public ? "public" : "private")
           << (fn.export_c ? " (`export_c`)" : "") << "\n";
        os << "- **Contract Strength:** **" << badge << "**";
        if (!fn.strength_reason.empty()) {
            os << " — " << fn.strength_reason;
        }
        os << "\n\n";

        os << "### Preconditions (`requires`)\n\n";
        if (fn.requires_english.empty()) {
            os << "_None — accepts all well-typed inputs._\n\n";
        } else {
            for (size_t i = 0; i < fn.requires_english.size(); ++i) {
                os << "- " << fn.requires_english[i];
                if (i < fn.requires_sexpr.size()) {
                    os << "  (`" << fn.requires_sexpr[i] << "`)";
                }
                os << "\n";
            }
            os << "\n";
        }

        os << "### Postconditions (`ensures`)\n\n";
        if (fn.ensures_english.empty()) {
            os << "_None declared._\n\n";
        } else {
            for (size_t i = 0; i < fn.ensures_english.size(); ++i) {
                os << "- " << fn.ensures_english[i];
                if (i < fn.ensures_sexpr.size()) {
                    os << "  (`" << fn.ensures_sexpr[i] << "`)";
                }
                os << "\n";
            }
            os << "\n";
        }

        os << "### Effects & Guarantees\n\n";
        os << "- **Allowed:** ";
        for (size_t i = 0; i < fn.allowed_effects.size(); ++i) {
            if (i > 0) {
                os << ", ";
            }
            os << fn.allowed_effects[i];
        }
        os << "\n";
        if (!fn.forbidden_effects.empty()) {
            os << "- **Guaranteed Forbidden:** ";
            for (size_t i = 0; i < fn.forbidden_effects.size(); ++i) {
                if (i > 0) {
                    os << ", ";
                }
                os << fn.forbidden_effects[i];
            }
            os << "\n";
        }
        os << "\n";

        if (!fn.loop_summaries.empty()) {
            os << "### Loops & Termination\n\n";
            for (const auto& ls : fn.loop_summaries) {
                os << "- " << ls << "\n";
            }
            os << "\n";
        }

        if (!fn.security_notes.empty()) {
            os << "### Security & Resource Notes\n\n";
            for (const auto& sn : fn.security_notes) {
                os << "- " << sn << "\n";
            }
            os << "\n";
        }

        if (!fn.valid_examples.empty()) {
            os << "### Concrete Examples (Valid Inputs)\n\n";
            os << "| Kind | Inputs | Observed Output (JIT) |\n";
            os << "|------|--------|-----------------------|\n";
            for (const auto& ex : fn.valid_examples) {
                os << "| `" << ex.kind << "` | `" << ex.summary << "` | "
                   << (ex.evaluated_jit ? ("`" + ex.observed_output + "`") : "_not evaluated_")
                   << " |\n";
            }
            os << "\n";
        }

        if (!fn.rejected_examples.empty()) {
            os << "### Near-Miss Rejected Inputs\n\n";
            for (const auto& ex : fn.rejected_examples) {
                os << "- `" << ex.summary << "`\n";
            }
            os << "\n";
        }

        if (fn.mutations_audited) {
            os << "### Spec Ambiguity Audit\n\n";
            os << "- **Mutants Audited:** " << fn.total_mutants
               << " (killed by contract: " << fn.killed_by_contract
               << ", killed by test: " << fn.killed_by_test
               << ", surviving ambiguities: " << fn.ambiguity_questions.size() << ")\n\n";
            for (size_t i = 0; i < fn.ambiguity_questions.size(); ++i) {
                const auto& q = fn.ambiguity_questions[i];
                os << "#### Ambiguity #" << (i + 1) << " (`" << q.mutant_id << "` — `"
                   << q.operator_name << "`)\n\n";
                os << q.question_text << "\n\n";
                if (!q.suggested_test_sexpr.empty()) {
                    os << "Suggested pinning test:\n```telos\n"
                       << q.suggested_test_sexpr << "\n```\n\n";
                }
            }
        }
    }

    return os.str();
}

}  // namespace telos
