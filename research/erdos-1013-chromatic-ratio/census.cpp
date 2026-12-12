// Exact palette transversals on the House of Graphs order-22 file.
// Compile with a C++20 compiler. See screen.md for the proof and invocation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Word = std::uint64_t;
constexpr int n = 22, k = 5;
constexpr Mask full = (Mask{1} << n) - 1;
constexpr Mask bit(int v) { return Mask{1} << v; }
constexpr Mask low(Mask x) { return x & -x; }

struct Family {
    std::vector<Word> bits = std::vector<Word>((full + 1) / 64);

    bool has(Mask x) const { return (bits[x >> 6] >> (x & 63)) & 1; }
    void add(Mask x) { bits[x >> 6] |= Word{1} << (x & 63); }

    // Boolean subset transform. The low six coordinates are inside each word.
    void upward() {
        for (int i = 0; i < 6; ++i) {
            Word from = 0;
            for (int j = 0; j < 64; ++j)
                if (!(j & bit(i))) from |= Word{1} << j;
            for (auto& w : bits) w |= (w & from) << bit(i);
        }
        for (std::size_t step = 1; step < bits.size(); step *= 2)
            for (std::size_t start = 0; start < bits.size(); start += 2 * step)
                for (std::size_t j = start; j < start + step; ++j)
                    bits[j + step] |= bits[j];
    }

    // Called after upward(). Minimize the number selected by maximizing
    // the size of an omitted set that contains no member of the family.
    int minimum_transversal() const {
        if (has(0)) throw std::runtime_error("empty constraint");
        int omitted = 0;
        for (Mask i = 0; i < bits.size(); ++i)
            for (Word w = ~bits[i]; w; w &= w - 1) {
                Mask x = (i << 6) | std::countr_zero(w);
                omitted = std::max(omitted, std::popcount(x));
            }
        return n - omitted;
    }
};

struct Graph {
    std::array<Mask, n> adj{};

    explicit Graph(const std::string& line) {
        if (line.size() != 40 || line[0] != 63 + n)
            throw std::runtime_error("expected a graph6 row of order 22");
        int b = 0;
        for (int v = 0; v < n; ++v)
            for (int u = 0; u < v; ++u, ++b) {
                int val = line[1 + b / 6] - 63;
                if (val < 0 || val > 63) throw std::runtime_error("bad graph6 character");
                if ((val >> (5 - b % 6)) & 1) {
                    adj[u] |= bit(v);
                    adj[v] |= bit(u);
                }
            }
        for (int v = 0; v < n; ++v)
            if (adj[v] & neighbors(adj[v])) throw std::runtime_error("triangle");
    }

    Mask neighbors(Mask x) const {
        Mask out = 0;
        for (; x; x &= x - 1) out |= adj[std::countr_zero(x)];
        return out;
    }

    std::vector<Mask> maximal_independent() const {
        std::vector<Mask> sets{0};
        for (int v = 0; v < n; ++v) {
            auto count = sets.size();
            for (std::size_t i = 0; i < count; ++i)
                if (!(sets[i] & adj[v])) sets.push_back(sets[i] | bit(v));
        }
        std::erase_if(sets, [&](Mask x) { return (x | neighbors(x)) != full; });
        return sets;
    }

    static std::vector<Mask> next_level(const std::vector<Mask>& prev,
                                        const std::vector<Mask>& independent) {
        Family complements;
        std::vector<Mask> candidates;
        for (Mask t : prev) for (Mask i : independent) {
            Mask x = full ^ (t | i);
            if (!complements.has(x)) {
                complements.add(x);
                candidates.push_back(x);
            }
        }
        complements.upward();
        if (complements.has(0)) throw std::runtime_error("graph uses fewer than five colors");
        std::vector<Mask> out;
        for (Mask x : candidates) {
            Mask rest = x;
            while (rest && !complements.has(x ^ low(rest))) rest &= rest - 1;
            if (!rest) out.push_back(full ^ x);
        }
        return out;
    }

    // Enumerate proper colorings of the complement of a maximal r-colorable
    // set, disregarding color permutations. A new color always gets index used.
    void enumerate(Mask left, int target, int used, std::array<Mask, k>& classes,
                   Family& constraints, Family& singleton, std::uint64_t& count) const {
        if (!left) {
            if (used != target) throw std::runtime_error("unused color");
            Mask w = full;
            for (int i = 0; i < used; ++i) w &= neighbors(classes[i]);
            constraints.add(w);
            for (int i = 0; i < used; ++i)
                if (std::has_single_bit(classes[i])) singleton.add(w);
            ++count;
            return;
        }
        int v = std::countr_zero(left);
        for (int i = 0; i < std::min(target, used + 1); ++i) {
            if (adj[v] & classes[i]) continue;
            classes[i] |= bit(v);
            enumerate(left ^ bit(v), target, std::max(used, i + 1), classes, constraints, singleton, count);
            classes[i] ^= bit(v);
        }
    }
};

int main() {
    std::array<std::array<int, n + 1>, k> freq{};
    std::array<std::uint64_t, k> maximal{}, colorings{};
    std::string row;
    int number = 0;
    while (std::cin >> row) {
        Graph g(row);
        auto independent = g.maximal_independent();
        auto level = independent;
        std::cout << ++number;
        for (int r = 2; r < k; ++r) {
            level = Graph::next_level(level, independent);
            maximal[r] += level.size();
            Family constraints, singleton;
            std::array<Mask, k> classes{};
            auto start = colorings[r];
            for (Mask t : level)
                g.enumerate(full ^ t, k - r, 0, classes, constraints, singleton, colorings[r]);
            if (start == colorings[r]) throw std::runtime_error("no five-coloring");
            constraints.upward();
            int value = constraints.minimum_transversal();
            // A private label outside the palette is a singleton in the complement.
            singleton.upward();
            if (singleton.bits != constraints.bits) {
                std::array<int, n + 1> gaps{};
                std::cerr << "row " << number << " r=" << r << " private minimum "
                          << singleton.minimum_transversal() << " minimal missed masks";
                for (Mask x = 0; x <= full; ++x) {
                    if (!constraints.has(x) || singleton.has(x)) continue;
                    ++gaps[n - std::popcount(x)];
                    Mask rest = x;
                    while (rest && !constraints.has(x ^ low(rest))) rest &= rest - 1;
                    if (!rest) std::cerr << ' ' << x;
                }
                std::cerr << " gaps by selected size";
                for (int i = 0; i <= n; ++i) if (gaps[i])
                    std::cerr << ' ' << i << '=' << gaps[i];
                std::cerr << '\n';
            }
            ++freq[r][value];
            std::cout << ' ' << value;
        }
        std::cout << std::endl;
    }
    if (number != 80) throw std::runtime_error("expected 80 rows");
    for (int r = 2; r < k; ++r) {
        std::cout << "r=" << r << " maximal=" << maximal[r]
                  << " colorings=" << colorings[r] << " counts";
        for (int t = 0; t <= n; ++t) if (freq[r][t])
            std::cout << ' ' << t << '=' << freq[r][t];
        std::cout << '\n';
    }
}
