// Exact certificates for palindromic binary partitions with consecutive peak shifts.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

using Bits = std::uint64_t;
constexpr int limit = 56;
using Values = std::array<int, limit>;
using Matrix = std::array<Values, limit>;

// Mirror the bits of a right-aligned half-word to produce its left-hand copy.
Bits reverse_bits(Bits x) {
    x = ((x >> 1) & 0x5555555555555555ULL) | ((x & 0x5555555555555555ULL) << 1);
    x = ((x >> 2) & 0x3333333333333333ULL) | ((x & 0x3333333333333333ULL) << 2);
    x = ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL) | ((x & 0x0f0f0f0f0f0f0f0fULL) << 4);
    x = ((x >> 8) & 0x00ff00ff00ff00ffULL) | ((x & 0x00ff00ff00ff00ffULL) << 8);
    x = ((x >> 16) & 0x0000ffff0000ffffULL) | ((x & 0x0000ffff0000ffffULL) << 16);
    return (x >> 32) | (x << 32);
}

bool passes_endpoint_test(Bits red, Bits blue, const Values& active, int count, int peak) {
    Bits red_ends = 0, blue_ends = 0;
    for (int j = 0; j < count; ++j) {
        const int k = active[j];
        red_ends |= red & ((blue << k) | (blue >> k));
        blue_ends |= blue & ((red << k) | (red >> k));
    }
    const int r = std::popcount(red_ends), b = std::popcount(blue_ends);
    return peak * (r + b) <= r * b;
}

Matrix slope_polynomials(Bits red, int size, const Values& active, int count) {
    Matrix slopes{};
    Values a{}, v{};
    for (int i = 0; i < size; ++i) a[i] = (red >> i) & 1;
    for (int s = 1; s <= size / 2; ++s) {
        for (int i = 0; i < size; ++i)
            v[i] = a[(i+s) % size] + a[(i+size-s) % size] - 2*a[i];
        for (int j = 0; j < count; ++j) {
            const int k = active[j];
            int value = 0;
            for (int i = 0; i < size-k; ++i)
                value += v[i] * (1-a[i+k]) - a[i] * v[i+k];
            slopes[j][s] = slopes[j][size-s] = value;
        }
    }
    return slopes;
}

bool geometric_descent(Bits red, int size, const Values& active, int count) {
    const Matrix slopes = slope_polynomials(red, size, active, count);
    // Each coefficient has absolute value <= 4*size. The numerator of a
    // Horner step is bounded by 100*size*(4*size*scale+1), below 2^49.
    constexpr std::int64_t scale = std::int64_t{1} << 28;
    for (int numerator = 1; numerator <= 100; ++numerator) {
        bool success = true;
        for (int j = 0; j < count && success; ++j) {
            std::int64_t upper = 0;
            for (int s = size-1; s >= 1; --s) {
                // Round upwards at every Horner step, including for negative values.
                const std::int64_t product = numerator * upper;
                upper = scale * slopes[j][s] + product / 101 + (product % 101 > 0);
            }
            success = upper < 0;
        }
        if (success) return true;
    }
    return false;
}

struct Totals {
    std::int64_t enumerated = 0, triple = 0, quadruple = 0;
    int hard_triple = 0, hard_quadruple = 0, hard_adjacent_endpoint = 0, failed = 0;
};

void inspect(Bits red, int size, Totals& totals) {
    ++totals.enumerated;
    const Bits blue = ((Bits{1} << size) - 1) ^ red;
    Values counts{}, active{};
    int peak = 0;
    for (int k = 1; k < size; ++k) {
        counts[k] = std::popcount(red & (blue >> k));
        peak = std::max(peak, counts[k]);
    }
    int run = 0, longest = 0, count = 0;
    for (int k = 1; k < size; ++k) {
        if (counts[k] != peak) {
            run = 0;
            continue;
        }
        active[count++] = k;
        longest = std::max(longest, ++run);
    }
    totals.triple += longest >= 3;
    totals.quadruple += longest >= 4;
    // Uniform mixing with a one-distance correction covers its weak case.
    if (longest < 2 || active[0] >= size-4*peak) return;
    const bool endpoint = passes_endpoint_test(red, blue, active, count, peak);
    totals.hard_adjacent_endpoint += endpoint;
    if (longest < 3 && !endpoint) return;
    totals.hard_triple += longest >= 3;
    totals.hard_quadruple += longest >= 4;
    if (!geometric_descent(red, size, active, count)) {
        if (totals.failed < 5) std::cerr << "Witness missing at size " << size << ", bits " << red << '\n';
        ++totals.failed;
    }
}

int main() {
    Totals totals;
    // A balanced palindrome has length divisible by four. Complement fixes the first bit.
    for (int size = 4; size <= limit; size += 4) {
        const int half = size / 2;
        Bits free_bits = (Bits{1} << (half/2-1)) - 1;
        while (free_bits < (Bits{1} << (half-1))) {
            const Bits word = (free_bits << 1) | 1;
            inspect(word | (reverse_bits(word) >> (64-size)), size, totals);
            if (free_bits == 0) break;
            const Bits step = free_bits & -free_bits, next = free_bits + step;
            free_bits = next | ((next ^ free_bits) >> (std::countr_zero(step) + 2));
        }
    }
    std::cout << "Complement representatives " << totals.enumerated << ", 3+ ties " << totals.triple
              << ", 4+ ties " << totals.quadruple << ", uniform fails with 3+ " << totals.hard_triple
              << ", with 4+ " << totals.hard_quadruple << ", endpoint passes with 2+ and uniform fails "
              << totals.hard_adjacent_endpoint << ", missing geometric certificates " << totals.failed << '\n';
    return totals.enumerated != 27088870 || totals.triple != 285698 || totals.quadruple != 44046
        || totals.hard_triple != 3722 || totals.hard_quadruple != 802
        || totals.hard_adjacent_endpoint != 17464 || totals.failed != 0;
}
