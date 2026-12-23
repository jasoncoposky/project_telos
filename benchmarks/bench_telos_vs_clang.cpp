#include "telos_kernels.h"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

extern "C" {
[[noreturn]] void telos_bench_bounds_trap(void) {
    std::abort();
}

uint32_t cpp_raw_djb2_hash(const uint8_t* ptr, int64_t len) noexcept;
uint32_t cpp_checked_djb2_hash(const uint8_t* ptr, int64_t len) noexcept;
uint64_t cpp_raw_sum_slice_u8(const uint8_t* ptr, int64_t len) noexcept;
uint64_t cpp_checked_sum_slice_u8(const uint8_t* ptr, int64_t len) noexcept;
int64_t cpp_raw_generic_clamp_sum(const int64_t* ptr, int64_t len, int64_t lo, int64_t hi) noexcept;
int64_t cpp_checked_generic_clamp_sum(const int64_t* ptr, int64_t len, int64_t lo, int64_t hi) noexcept;
}

namespace {

template <typename T>
inline void do_not_optimize(T const& value) {
    asm volatile("" : : "r,m"(value) : "memory");
}

struct Stats {
    double median_ns = 0.0;
    double min_ns = 0.0;
    double p95_ns = 0.0;
    double gbps = 0.0;
};

template <typename Fn>
Stats measure(Fn&& fn, size_t iters_per_sample, size_t bytes_per_call, int samples = 15) {
    for (size_t i = 0; i < std::max<size_t>(1000, iters_per_sample / 10); ++i) {
        auto r = fn();
        do_not_optimize(r);
    }

    std::vector<double> ns_samples;
    ns_samples.reserve(static_cast<size_t>(samples));
    for (int s = 0; s < samples; ++s) {
        const auto t0 = std::chrono::steady_clock::now();
        for (size_t i = 0; i < iters_per_sample; ++i) {
            auto r = fn();
            do_not_optimize(r);
        }
        const auto t1 = std::chrono::steady_clock::now();
        const double total_ns =
            static_cast<double>(std::chrono::duration_cast<std::chrono::nanoseconds>(t1 - t0).count());
        ns_samples.push_back(total_ns / static_cast<double>(iters_per_sample));
    }

    std::sort(ns_samples.begin(), ns_samples.end());
    Stats st;
    st.min_ns = ns_samples.front();
    st.median_ns = ns_samples[ns_samples.size() / 2];
    st.p95_ns = ns_samples[(ns_samples.size() * 95) / 100];
    st.gbps = (static_cast<double>(bytes_per_call) / st.median_ns);
    return st;
}

void print_row(const std::string& name, const Stats& telos_st, const Stats& raw_st, const Stats& chk_st) {
    const double vs_raw = raw_st.median_ns / telos_st.median_ns;      // >1.0 = Telos faster than raw C++
    const double vs_chk = chk_st.median_ns / telos_st.median_ns;      // >1.0 = Telos faster than bounds-checked C++
    std::cout << "| " << std::left << std::setw(28) << name
              << " | " << std::right << std::fixed << std::setprecision(1) << std::setw(8) << telos_st.median_ns << " ns"
              << " | " << std::setw(8) << raw_st.median_ns << " ns"
              << " | " << std::setw(8) << chk_st.median_ns << " ns"
              << " | " << std::setprecision(2) << std::setw(6) << telos_st.gbps << " GB/s"
              << " | " << std::setw(6) << vs_raw << "x"
              << " | " << std::setw(6) << vs_chk << "x |\n";
}

}  // namespace

int main() {
    std::vector<uint8_t> buf64(64);
    for (size_t i = 0; i < buf64.size(); ++i) buf64[i] = static_cast<uint8_t>((i * 37u + 13u) & 0xFFu);

    std::vector<uint8_t> buf1024(1024);
    for (size_t i = 0; i < buf1024.size(); ++i) buf1024[i] = static_cast<uint8_t>((i * 73u + 29u) & 0xFFu);

    std::vector<uint8_t> buf4096(4096);
    for (size_t i = 0; i < buf4096.size(); ++i) buf4096[i] = static_cast<uint8_t>((i * 19u + 7u) & 0xFFu);

    std::vector<int64_t> buf_i64(1024);
    for (size_t i = 0; i < buf_i64.size(); ++i) {
        buf_i64[i] = static_cast<int64_t>((static_cast<int64_t>(i) * 193 - 90000) % 2000);
    }

    const telos_slice_u8 s64{buf64.data(), static_cast<int64_t>(buf64.size())};
    const telos_slice_u8 s1024{buf1024.data(), static_cast<int64_t>(buf1024.size())};
    const telos_slice_u8 s4096{buf4096.data(), static_cast<int64_t>(buf4096.size())};
    const telos_slice_i64 si64{buf_i64.data(), static_cast<int64_t>(buf_i64.size())};

    if (telos_djb2_hash(s64) != cpp_raw_djb2_hash(buf64.data(), 64) ||
        telos_djb2_hash(s64) != cpp_checked_djb2_hash(buf64.data(), 64)) {
        std::cerr << "FAIL: djb2_hash(64B) mismatch\n";
        return 1;
    }
    if (telos_djb2_hash(s1024) != cpp_raw_djb2_hash(buf1024.data(), 1024) ||
        telos_djb2_hash(s1024) != cpp_checked_djb2_hash(buf1024.data(), 1024)) {
        std::cerr << "FAIL: djb2_hash(1024B) mismatch\n";
        return 1;
    }
    if (telos_sum_slice_u8(s4096) != cpp_raw_sum_slice_u8(buf4096.data(), 4096) ||
        telos_sum_slice_u8(s4096) != cpp_checked_sum_slice_u8(buf4096.data(), 4096)) {
        std::cerr << "FAIL: sum_slice_u8(4096B) mismatch\n";
        return 1;
    }
    if (telos_generic_clamp_sum(si64, -250, 250) != cpp_raw_generic_clamp_sum(buf_i64.data(), 1024, -250, 250) ||
        telos_generic_clamp_sum(si64, -250, 250) != cpp_checked_generic_clamp_sum(buf_i64.data(), 1024, -250, 250)) {
        std::cerr << "FAIL: generic_clamp_sum<i64>(1024) mismatch\n";
        return 1;
    }

    std::cout << "Bit-for-bit equivalence: PASS (all 4 kernels identical across Telos / Clang-raw / Clang-checked)\n\n";
    std::cout << "| Workload                     | Telos (-O3) | Clang raw   | Clang chk   | Telos BW    | Speedup vs Raw | Speedup vs Chk |\n";
    std::cout << "| :---                         |        ---: |        ---: |        ---: |        ---: |           ---: |           ---: |\n";

    {
        auto t = measure([&]() { return telos_djb2_hash(s64); }, 500000, 64);
        auto r = measure([&]() { return cpp_raw_djb2_hash(buf64.data(), 64); }, 500000, 64);
        auto c = measure([&]() { return cpp_checked_djb2_hash(buf64.data(), 64); }, 500000, 64);
        print_row("djb2_hash (64 B)", t, r, c);
    }
    {
        auto t = measure([&]() { return telos_djb2_hash(s1024); }, 50000, 1024);
        auto r = measure([&]() { return cpp_raw_djb2_hash(buf1024.data(), 1024); }, 50000, 1024);
        auto c = measure([&]() { return cpp_checked_djb2_hash(buf1024.data(), 1024); }, 50000, 1024);
        print_row("djb2_hash (1024 B)", t, r, c);
    }
    {
        auto t = measure([&]() { return telos_sum_slice_u8(s4096); }, 100000, 4096);
        auto r = measure([&]() { return cpp_raw_sum_slice_u8(buf4096.data(), 4096); }, 100000, 4096);
        auto c = measure([&]() { return cpp_checked_sum_slice_u8(buf4096.data(), 4096); }, 100000, 4096);
        print_row("sum_slice_u8 (4096 B)", t, r, c);
    }
    {
        auto t = measure([&]() { return telos_generic_clamp_sum(si64, -250, 250); }, 100000, 8192);
        auto r = measure([&]() { return cpp_raw_generic_clamp_sum(buf_i64.data(), 1024, -250, 250); }, 100000, 8192);
        auto c = measure([&]() { return cpp_checked_generic_clamp_sum(buf_i64.data(), 1024, -250, 250); }, 100000, 8192);
        print_row("generic_clamp_sum<i64> (8KB)", t, r, c);
    }

    return 0;
}
