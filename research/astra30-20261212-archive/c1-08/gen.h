// A self-contained check for Zhu's game with three old colors and one new color.
// Build with a C++17 compiler. The optional arguments select a range of orders.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

using Bits = unsigned;
using OKy = std::uint64_t;
using Lists = std::array<Bits, 3>;  // one FORBIDDEN set for each old color
constexpr int limit = 10;

inline Bits bit(int i) { return 1u << i; }
inline int count(Bits x) { return __builtin_popcount(x); }
inline int index_of(Bits x) { return __builtin_ctz(x); }
inline bool single(Bits x) { return x && !(x & (x - 1)); }

struct OGraph {
    int n = 0;
    std::array<Bits, limit> adj{};

    Bits all() const { return bit(n) - 1; }

    OGraph add(Bits neighbors) const {
        OGraph h = *this;
        h.adj[n] = neighbors;
        for (int i = 0; i < n; ++i)
            if (neighbors & bit(i)) h.adj[i] |= bit(n);
        ++h.n;
        return h;
    }

    // Maximize the upper triangle over orders sorted first by degree and then
    // by counts of neighbors of each degree. Permute every tied block.
    unsigned canonical() const {
        std::array<OKy, limit> label{};
        std::array<int, limit> order{};
        for (int i = 0; i < n; ++i) {
            order[i] = i;
            label[i] = OKy(count(adj[i])) << 40;
            for (int j = 0; j < n; ++j)
                if (adj[i] & bit(j)) label[i] += OKy(1) << (4 * count(adj[j]));
        }
        std::sort(order.begin(), order.begin() + n, [&](int a, int b) {
            return label[a] != label[b] ? label[a] > label[b] : a < b;
        });
        unsigned best = 0;
        auto visit = [&](auto &&self, int first) -> void {
            if (first == n) {
                unsigned code = 0;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < i; ++j)
                        code = 2 * code + !!(adj[order[i]] & bit(order[j]));
                best = std::max(best, code);
                return;
            }
            int end = first + 1;
            while (end < n && label[order[first]] == label[order[end]]) ++end;
            do {
                self(self, end);
            } while (std::next_permutation(order.begin() + first, order.begin() + end));
        };
        visit(visit, 0);
        return best;
    }
};

std::vector<OGraph> extend(const std::vector<OGraph> &previous) {
    std::vector<OGraph> result;
    std::set<unsigned> seen;
    for (const OGraph &g : previous)
        for (Bits neighbors = 0; neighbors <= g.all(); ++neighbors) {
            OGraph h = g.add(neighbors);
            if (seen.insert(h.canonical()).second) result.push_back(h);
        }
    return result;
}

// Use AVAILABLE sets internally. Every move deletes its vertex from all sets
// and its neighbors from the single set for the color played.
