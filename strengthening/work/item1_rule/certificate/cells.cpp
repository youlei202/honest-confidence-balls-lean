// Integral lower bounds using only integers. Compile with a C++17 compiler.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using i64 = std::int64_t;
using u64 = std::uint64_t;
constexpr i64 G = 1LL << 15;  // scale of (minus) beta
constexpr i64 gate = 78 * 64 * 64;
constexpr u64 unit = 1ULL << 32;

std::vector<u64> read_table(const char* name, std::size_t count) {
    std::ifstream file(name, std::ios::binary);
    std::vector<u64> result(count);
    for (auto& val : result) {
        val = 0;
        for (unsigned j = 0; j < 8; ++j) {
            int byte = file.get();
            if (byte < 0) throw std::runtime_error(name);
            val |= (u64(byte) << (8*j));
        }
        if (val > unit) throw std::runtime_error(name);
    }
    if (file.peek() != EOF) throw std::runtime_error(name);
    return result;
}

i64 square(i64 x) { return x*x; }
i64 div_up(i64 x, i64 y) { return (x+y-1)/y; }

// v, r and s are in units of 1/64. gamma is in units of 1/G.
// The independent rectangle overbounds the two correlated occurrences of gamma.
u64 conditional(const std::vector<u64>& table, i64 s, i64 v, i64 r,
                i64 gamma_lo, i64 gamma_hi) {
    i64 prod_lo = v * (v < 0 ? gamma_hi : gamma_lo);
    i64 prod_hi = (v+1) * (v+1 < 0 ? gamma_lo : gamma_hi);
    i64 first_sq = std::max(square(s*G-prod_lo), square(s*G-prod_hi));
    i64 perp_sq = square((r+1)*gamma_hi);
    // ceil(128 lambda_hi), lambda=(first_sq+perp_sq)/(2*64^2*G^2).
    i64 index = div_up(first_sq+perp_sq, 1LL << 36);
    return table.at(index);
}

int main() {
    auto zw = read_table("z.bin",1024);
    auto rw = read_table("r.bin",896);
    auto small = read_table("small.bin",256*128+1);
    auto large = read_table("large.bin",256*128+1);
    // Strict inequalities also ensure all uint64 accumulations fit (<= 2^64-1).
    if (std::accumulate(zw.begin(),zw.end(),u64(0)) >= unit ||
        std::accumulate(rw.begin(),rw.end(),u64(0)) >= unit)
        throw std::runtime_error("unexpected marginal mass");
    std::cout << "s_times_64,lower_times_2pow32\n";
    for (i64 s = 0; s <= 752; s += 4) {
        u64 outer = 0;
        for (i64 z = -512; z < 512; ++z) {
            if (!zw[z+512]) continue;
            i64 v = s+z;
            // v and v+1 are consecutive integers; no cell straddles zero internally.
            i64 min_v2 = std::min(square(v),square(v+1));
            i64 max_v2 = std::max(square(v),square(v+1));
            u64 inner = 0;
            for (i64 r = 0; r < 896; ++r) {
                if (!rw[r]) continue;
                i64 min_d2 = min_v2+square(r), max_d2 = max_v2+square(r+1);
                u64 lower = unit;
                if (min_d2 <= gate)
                    lower = conditional(small,s,v,r,G/3,div_up(G,3));
                if (max_d2 > gate) {
                    constexpr i64 numer = G*883*4096;
                    i64 g_lo = G-div_up(numer,25*std::max(min_d2,gate));
                    i64 g_hi = G-numer/(25*max_d2);
                    lower = std::min(lower,conditional(large,s,v,r,g_lo,g_hi));
                }
                inner += lower*rw[r];
            }
            outer += (inner >> 32)*zw[z+512];
        }
        std::cout << s << ',' << (outer >> 32) << '\n';
    }
}
