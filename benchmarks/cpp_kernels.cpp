#include <stddef.h>
#include <stdint.h>

extern "C" {

// External non-inline bounds trap used by checked C++ spans (matches hardened C++/Rust panic path)
[[noreturn]] void telos_bench_bounds_trap(void);

}  // extern "C"

namespace {

template <typename T>
inline T cpp_clamp_t(T x, T lo, T hi) noexcept {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

// Runtime bounds-checked element load that cannot be elided across an opaque length witness
// (models runtime-checked spans when static proof is unavailable).
template <typename T>
inline T checked_load(const T* ptr, int64_t len, int64_t idx) noexcept {
    // Opaque compiler barrier on len simulates dynamic bounds check where the optimizer
    // cannot statically prove idx < len (e.g. cross-API span / non-trivial invariant).
    int64_t dyn_len = len;
    asm volatile("" : "+r"(dyn_len));
    if (static_cast<uint64_t>(idx) >= static_cast<uint64_t>(dyn_len)) [[unlikely]] {
        telos_bench_bounds_trap();
    }
    return ptr[idx];
}

}  // namespace

extern "C" {

// 1a. Unchecked raw-pointer DJB2 hash (Clang-18 -O3 -march=native baseline)
uint32_t cpp_raw_djb2_hash(const uint8_t* ptr, int64_t len) noexcept {
    uint32_t hash = 5381u;
    for (int64_t i = 0; i < len; ++i) {
        hash = ((hash << 5u) + hash) + static_cast<uint32_t>(ptr[i]);
    }
    return hash;
}

// 1b. Runtime bounds-checked DJB2 hash (Clang-18 -O3 -march=native)
uint32_t cpp_checked_djb2_hash(const uint8_t* ptr, int64_t len) noexcept {
    uint32_t hash = 5381u;
    for (int64_t i = 0; i < len; ++i) {
        hash = ((hash << 5u) + hash) + static_cast<uint32_t>(checked_load(ptr, len, i));
    }
    return hash;
}

// 2a. Unchecked raw-pointer u8 slice sum (Clang-18 -O3 -march=native baseline)
uint64_t cpp_raw_sum_slice_u8(const uint8_t* ptr, int64_t len) noexcept {
    uint64_t acc = 0;
    for (int64_t i = 0; i < len; ++i) {
        acc += static_cast<uint64_t>(ptr[i]);
    }
    return acc;
}

// 2b. Runtime bounds-checked u8 slice sum (Clang-18 -O3 -march=native)
uint64_t cpp_checked_sum_slice_u8(const uint8_t* ptr, int64_t len) noexcept {
    uint64_t acc = 0;
    for (int64_t i = 0; i < len; ++i) {
        acc += static_cast<uint64_t>(checked_load(ptr, len, i));
    }
    return acc;
}

// 3a. Unchecked C++ template<typename T> clamp sum (Clang-18 -O3 -march=native baseline)
int64_t cpp_raw_generic_clamp_sum(const int64_t* ptr, int64_t len, int64_t lo, int64_t hi) noexcept {
    int64_t acc = 0;
    for (int64_t i = 0; i < len; ++i) {
        acc += cpp_clamp_t<int64_t>(ptr[i], lo, hi);
    }
    return acc;
}

// 3b. Runtime bounds-checked C++ template<typename T> clamp sum (Clang-18 -O3 -march=native)
int64_t cpp_checked_generic_clamp_sum(const int64_t* ptr, int64_t len, int64_t lo, int64_t hi) noexcept {
    int64_t acc = 0;
    for (int64_t i = 0; i < len; ++i) {
        acc += cpp_clamp_t<int64_t>(checked_load(ptr, len, i), lo, hi);
    }
    return acc;
}

}  // extern "C"
