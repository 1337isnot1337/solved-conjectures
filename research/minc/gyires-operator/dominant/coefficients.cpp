// Enumerate the connected supports in the small-order row estimate.
// Run check.py here to compile this in a temporary directory and check the output.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

namespace {
constexpr int limit = 9;
constexpr int capacity = 1 << limit;
using Integer = std::int64_t;
using Levels = std::array<Integer, limit + 1>;

struct Enumeration {
    int n;
    int all;
    int cases = 0;
    int connected = 0;
    std::array<int, limit> p{}, q{};
    std::array<int, capacity> degrees{}, coefficient{};
    Levels maximum{};

    explicit Enumeration(int size) : n(size), all((1 << n) - 1) {
        for (int i = 1; i <= all; ++i) degrees[i] = degrees[i / 2] + i % 2;
    }

    // Enumerate supported permutations. Each contributes 2 per fixed row,
    // 1 + x_i for a P-edge, and 1 - x_i for a Q-edge.
    void matching(int i, int used, int moved, int minus) {
        if (i == n) {
            int weight = 1 << (n - degrees[moved]);
            for (int s = moved; ; s = (s - 1) & moved) {
                coefficient[s] += (degrees[s & minus] % 2 == 0 ? weight : -weight);
                if (s == 0) break;
            }
            return;
        }
        int row = 1 << i, left = 1 << p[i], right = 1 << q[i];
        if (!(used & row)) matching(i + 1, used | row, moved, minus);
        if (!(used & left)) matching(i + 1, used | left, moved | row, minus);
        if (!(used & right)) matching(i + 1, used | right, moved | row, minus | row);
    }

    void record() {
        ++cases;
        // Orbits under the permutations equal forward-reachable sets.
        int seen = 1;
        for (;;) {
            int previous = seen;
            for (int i = 0; i < n; ++i) {
                if (seen & (1 << i)) seen |= (1 << p[i]) | (1 << q[i]);
            }
            if (previous == seen) break;
        }
        if (seen != all) return;
        ++connected;

        coefficient.fill(0);
        matching(0, 0, 0, 0);
        Levels sums{};
        for (int mask = 0; mask <= all; ++mask) {
            Integer a = coefficient[mask];
            sums[degrees[mask]] += a * a;
        }
        for (int k = 0; k <= n; ++k) maximum[k] = std::max(maximum[k], sums[k]);
    }

    void second(int i, int used) {
        if (i == n) {
            record();
            return;
        }
        for (int j = 0; j < n; ++j) {
            if (j == i || j == p[i] || (used & (1 << j))) continue;
            q[i] = j;
            second(i + 1, used | (1 << j));
        }
    }

    // One P per cycle type, in weakly increasing order of cycle lengths.
    void first(int i, int smallest) {
        if (i == n) {
            second(0, 0);
            return;
        }
        for (int r = smallest; i + r <= n; ++r) {
            for (int j = 0; j < r; ++j) p[i + j] = i + (j + 1) % r;
            first(i + r, r);
        }
    }
};
}  // namespace

int main() {
    for (int n = 3; n <= limit; ++n) {
        Enumeration search(n);
        search.first(0, 2);
        std::cout << n << ' ' << search.cases << ' ' << search.connected;
        for (int k = 0; k <= n; ++k) std::cout << ' ' << search.maximum[k];
        std::cout << '\n';
    }
}
