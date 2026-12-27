// Exhaustive checks for the self-embedding bound. C++20, standard library only.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string_view>

namespace {
using Mask = unsigned;
using Count = std::uint64_t;
constexpr int limit = 15;
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr Mask below(int i) { return bit(i) - 1; }
using Graph = std::array<Mask, limit>;

// Work with a sorted target degree sequence. A stored labeling is only required
// to be one of the labelings surviving the elementary swap comparisons.
struct Check {
    int n, cap, edges;
    std::array<int, limit> degree{}, image{};
    Graph g{};
    Count generated{}, exceptions{}, bad{};
    Check(int order, int maximum, int size) : n(order), cap(maximum), edges(size) {}

    // Test an assignment only against the already assigned neighbors.
    bool pack(int i, Mask unused) {
        if (i == n) return true;
        Mask possible = unused;
        for (Mask p = g[i] & below(i); p; p &= p - 1)
            possible &= ~g[image[std::countr_zero(p)]];
        for (; possible; possible &= possible - 1) {
            const int j = std::countr_zero(possible);
            image[i] = j;
            if (pack(i + 1, unused ^ bit(j))) return true;
        }
        return false;
    }

    bool example() const {
        if (n != 11 && n != 14) return false;
        int isolated = 0;
        for (int i = 0; i < n; ++i) {
            if (!g[i]) { ++isolated; continue; }
            const Mask group = g[i] | bit(i);
            if (std::popcount(group) != 4) return false;
            for (Mask p = g[i]; p; p &= p - 1) {
                const int j = std::countr_zero(p);
                if ((g[j] | bit(j)) != group) return false;
            }
        }
        return isolated == (n == 11 ? 3 : 2);
    }

    void verify() {
        ++generated;
        for (int i = 0; i < n; ++i)
            if (std::popcount(g[i]) != degree[i]) throw std::logic_error("degree");
        if (example()) { ++exceptions; return; }
        if (!pack(0, below(n))) {
            if (++bad <= 10) {
                std::cerr << "unhandled graph";
                for (int i = 0; i < n; ++i) std::cerr << ' ' << g[i];
                std::cerr << '\n';
            }
            return;
        }
        // Check every successful witness independently of the pruning rule.
        Mask used = 0;
        for (int i = 0; i < n; ++i) {
            used |= bit(image[i]);
            for (int j = 0; j < i; ++j)
                if ((g[i] & bit(j)) && (g[image[i]] & bit(image[j])))
                    throw std::logic_error("common edge");
        }
        if (used != below(n)) throw std::logic_error("not a permutation");
    }

    // In a lexicographically greatest adjacency matrix among labelings of
    // these degrees, swapping i with any earlier equal-degree vertex j
    // cannot increase the first differing bit.
    bool ordered(int i) const {
        for (int j = i - 1; j >= 0 && degree[j] == degree[i]; --j) {
            const Mask diff = (g[i] ^ g[j]) & ~(bit(i) | bit(j));
            if (diff && (g[i] & bit(std::countr_zero(diff)))) return false;
        }
        return true;
    }

    void row(int i) {
        if (i == n) { verify(); return; }
        const int need = degree[i] - std::popcount(g[i]);
        if (need >= 0 && need < n - i) choose(i, i + 1, need);
    }

    void choose(int i, int start, int need) {
        if (!need) {
            if (ordered(i)) row(i + 1);
            return;
        }
        for (int j = start; j <= n - need; ++j) {
            if (std::popcount(g[j]) == degree[j]) continue;
            // Later columns with equal degree and equal prefixes must get
            // their ones first. Swapping such columns and their rows proves it.
            if (j > i + 1 && degree[j - 1] == degree[j] && g[j - 1] == g[j])
                continue;
            g[i] |= bit(j);
            g[j] |= bit(i);
            choose(i, j + 1, need - 1);
            g[i] ^= bit(j);
            g[j] ^= bit(i);
        }
    }

    void sequences(int i, int bound, int sum) {
        if (sum < 0 || sum > (n - i) * bound) return;
        if (i == n) { row(0); return; }
        for (int d = std::min(sum, bound); d >= 0; --d) {
            degree[i] = d;
            sequences(i + 1, d, sum - d);
        }
    }

    void run() {
        sequences(0, cap, 2 * edges);
        std::cout << n << ' ' << cap << ' ' << edges << ' ' << generated << ' '
                  << exceptions << ' ' << bad << std::endl;
        if (!generated || bad || ((n == 11 || n == 14) && cap == 3 && !exceptions))
            throw std::runtime_error("unexpected enumeration");
    }
};
}

int main(int argc, char** argv) {
    std::cout << "n cap edges labelings examples unhandled\n";
    Check(8, 3, 7).run();
    for (int n = 9; n <= 14; ++n) Check(n, 3, 2 * n - 10).run();
    Check(15, 3, 21).run();
    Check(15, 3, 22).run();
    const int stop = argc == 2 && std::string_view(argv[1]) == "extended" ? 14 : 11;
    for (int n = 10; n <= stop; ++n)
        for (int d = 4; d <= n - 6; ++d) Check(n, d, 2 * n - 7 - d).run();
}
