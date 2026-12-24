// Optional independent finite audit for SHARP-ORDER.md. C++20, no dependencies.
// Enumerate the short and long graphs as disjoint subsets of the 15 pairs.
// Compare actual triangle equalities with a second, neighbourhood-based count.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <utility>

int main() {
    constexpr unsigned n = 6, pairs = n * (n - 1) / 2;
    constexpr unsigned all = (1u << pairs) - 1;
    std::pair<unsigned, unsigned> edge[pairs];
    unsigned k = 0;
    for (unsigned i = 0; i < n; ++i)
        for (unsigned j = 0; j < i; ++j)
            edge[k++] = {i, j};

    unsigned tested = 0;
    int minimum = pairs, mixed = pairs, proper = pairs;
    for (unsigned s = 0; s <= all; ++s) {
        const unsigned rest = all ^ s;
        for (unsigned l = rest;; l = (l - 1) & rest) {
            int d[n][n] = {};
            unsigned near[n] = {}, far[n] = {};
            for (unsigned e = 0; e < pairs; ++e) {
                const auto [a, b] = edge[e];
                const unsigned bit = 1u << e;
                // Give intermediate pairs distinct distances in (100, 200).
                d[a][b] = d[b][a] = (s & bit) ? 100 : (l & bit) ? 200 : 101 + int(e);
                if (s & bit) {
                    near[a] |= 1u << b;
                    near[b] |= 1u << a;
                }
                if (l & bit) {
                    far[a] |= 1u << b;
                    far[b] |= 1u << a;
                }
            }

            std::uint64_t sets = 0;
            for (const auto &[a, b] : edge) {
                unsigned direct = 0, mask = (1u << a) | (1u << b);
                for (unsigned x = 0; x < n; ++x) {
                    int p = d[a][x], q = d[x][b], r = d[a][b];
                    if (p + q == r || q + r == p || r + p == q)
                        direct |= 1u << x;
                }
                if (near[a] & (1u << b))
                    mask |= (near[a] & far[b]) | (far[a] & near[b]);
                if (far[a] & (1u << b))
                    mask |= near[a] & near[b];
                if (mask != direct) {
                    std::cerr << "Mismatch at " << s << ' ' << l << ' ' << a << ' ' << b << '\n';
                    return 1;
                }
                sets |= std::uint64_t{1} << direct;
            }

            const int count = std::popcount(sets);
            minimum = std::min(minimum, count);
            if (s && l && (s | l) != all)
                mixed = std::min(mixed, count);
            if (!(sets & (std::uint64_t{1} << ((1u << n) - 1))))
                proper = std::min(proper, count);
            ++tested;
            if (!l)
                break;
        }
    }

    std::cout << tested << " assignments, " << tested * pairs << " lines compared\n"
              << "Minimum " << minimum << ", with all three labels " << mixed
              << ", without a universal line " << proper << '\n';
    return (tested == 14348907 && minimum == 4 && mixed == 7 && proper == 7) ? 0 : 1;
}
