// Independent check of the equality classification and the sharp interval.
// Use C++20 with assertions enabled, as in HOOK-EQUALITY.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

#ifdef NDEBUG
#error Enable assertions.
#endif

namespace {
using Mask = std::uint64_t;
constexpr int limit = 32;
using Row = std::array<int, limit + 1>;

std::vector<Mask> gaps;
long long shapes = 0, pairs = 0, ties = 0, sharp = 0, comparisons = 0;

Mask bit(int j) { return Mask{1} << j; }

// A gap at j is possible exactly when no two positive nongaps sum to j.
// Keep a second copy of the nongap set reflected about limit/2.
// Fix 1 as a gap and all integers above k as nongaps.
void generate(int j, int k, Mask positive, Mask reflected) {
    if (j > k) {
        gaps.push_back((bit(k + 1) - 2) ^ positive);
        return;
    }
    if (!(positive & (reflected >> (limit - j)))) {
        generate(j + 1, k, positive, reflected);
    }
    generate(j + 1, k, positive | bit(j), reflected | bit(limit - j));
}

void check(const std::vector<int>& rows, int n) {
    if (rows.front() == rows.back()) return;
    int width = rows.front(), height = static_cast<int>(rows.size());
    Mask pivots = 0;
    for (int i = 0; i < height; ++i) pivots |= bit(rows[i] + height - 1 - i);

    // For each length j, count the pivot-hole pairs at distance j.
    Row frequency{};
    std::vector<Mask> layers;
    for (int j = 1; j <= n; ++j) {
        frequency[j] = std::popcount((pivots >> j) & ~pivots);
        while (static_cast<int>(layers.size()) < frequency[j]) layers.push_back(0);
        for (int r = 0; r < frequency[j]; ++r) layers[r] |= bit(j);
    }
    assert(std::accumulate(frequency.begin(), frequency.end(), 0) == n);

    int divisor = 1;
    if (width + height == n + 1) divisor = std::gcd(width - 1, height - 1);
    if (width + height == n) divisor = std::gcd(width, height);
    int expected = 0, last = n - 2;
    for (int m = 2; m <= divisor; ++m) expected += (divisor % m == 0);
    for (Mask g : gaps) {
        int excess = -std::popcount(g);
        for (Mask layer : layers) excess += std::popcount(g & layer);
        assert(excess >= 0);
        if (excess) continue;
        ++ties;
        --expected;
        int m = std::countr_zero(~g & ~Mask{1});
        assert(m >= 2 && divisor % m == 0);
        for (int j = 1; j <= n - 2; ++j) assert(bool(g & bit(j)) == bool(j % m));
        last = std::min(last, static_cast<int>(std::bit_width(g)) - 2);
    }
    assert(expected == 0);
    ++shapes;
    pairs += static_cast<long long>(gaps.size());
    if (n < 7) return;

    // Logarithmic derivative of the normalized hook product times (1-q).
    // Reconstruct the differences themselves by the Euler recurrence.
    int cutoff = n - 4 + n % 2;
    assert(last >= cutoff);
    std::array<__int128, limit + 1> diff{};
    Row weight{};
    diff[0] = 1;
    for (int i = 1; i <= n - 2; ++i) {
        for (int j = i; j <= n - 2; j += i) {
            weight[j] += i * (frequency[i] - 1 - (i == 1));
        }
        for (int r = 1; r <= i; ++r) diff[i] += weight[r] * diff[i - r];
        assert(diff[i] % i == 0);
        diff[i] /= i;
        if (i <= last) {
            assert(diff[i] >= 0);
            ++comparisons;
        }
    }
    if (width == n - 2 && height == 2 + n % 2) {
        assert(diff[cutoff + 1] == -1);
        ++sharp;
    }
}

void enumerate(std::vector<int>& rows, int n, int left) {
    if (!left) return check(rows, n);
    int top = std::min(left, rows.empty() ? left : rows.back());
    for (int k = top; k > 0; --k) {
        rows.push_back(k);
        enumerate(rows, n, left - k);
        rows.pop_back();
    }
}
}  // namespace

int main() {
    std::vector<int> rows;
    for (int n = 3; n <= limit; ++n) {
        gaps.clear();
        generate(2, n - 2, 0, 0);
        enumerate(rows, n, n);
        std::cout << n << " gap_sets=" << gaps.size() << " shapes=" << shapes
                  << " pairs=" << pairs << " equalities=" << ties
                  << " comparisons=" << comparisons << " sharp=" << sharp << '\n';
    }
}
