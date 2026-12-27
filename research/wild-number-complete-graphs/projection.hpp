// Shared matching templates and counts for regroup42.cpp and regroup43.cpp.
#pragma once
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace projection {
using Bits = std::uint64_t;
using Part = std::array<int, 3>;
using std::popcount;
constexpr int W = 511, S = 31;

inline void require(bool ok) {
    if (!ok) throw std::logic_error("exterior assignment check failed");
}

struct Model {
    std::vector<int> edges, triples;
    std::vector<Part> parts;

    Model() {
        for (unsigned t = 0; t <= W; ++t) {
            if (popcount(t) == 2) edges.push_back(t);
            if (popcount(t) == 3) triples.push_back(t);
        }
        for (int a : triples) for (int b : triples)
            if (a < b && !(a & b) && b < (W ^ a ^ b)) parts.push_back({a, b, W ^ a ^ b});
        require(edges.size() == 36 && triples.size() == 84 && parts.size() == 280);
    }

    // p is the exterior root partner, or zero for F,G. The points in m
    // are paired to ordinary interior vertices. For H, generate a D star
    // and forget its centre's role as a root partner.
    template<class Save>
    void generate(char kind, int p, int m, int left, Save& save,
                  int next = 0, Bits used = 0) const {
        if (left) {
            for (int i = next; i < 36; ++i)
                if ((edges[i] & m) == edges[i])
                    generate(kind, p, m ^ edges[i], left-1, save, i+1, used | (Bits{1} << i));
            return;
        }
        auto add = [&](int q, std::vector<int>& v) {
            for (Bits b = used; b; b &= b-1) v.push_back(q | edges[std::countr_zero(b)]);
        };
        std::vector<int> v;
        if (p) add(p, v);
        if (kind == 'O') {
            for (int t : triples)
                if ((m & t) == t && t < (m ^ t)) save(kind, p, used, {v.front(), t, m ^ t});
        } else if (kind == 'I') {
            for (int a = m; a; a &= a-1) {
                auto w = v;
                add(a & -a, w);
                w.push_back(m ^ (a & -a));
                save(kind, p, used, w);
            }
        } else if (kind == 'G') {
            for (int t : triples) if ((m & t) == t) save(kind, p, used, {t});
        } else {
            if (kind == 'J')
                for (int a = m; a; a &= a-1) add(a & -a, v);
            if (kind != 'C') v.push_back(m | p);
            save(kind, p, used, v);
        }
    }

    template<class Save>
    void templates(Save save) const {
        for (int p = 1; p <= W; p *= 2)
            for (char c : {'O','I','C','D','J'})
                generate(c, p, W ^ p, c == 'O' ? 1 : (c == 'I' || c == 'C') ? 2 : 3, save);
        generate('F', 0, W, 3, save);
        generate('G', 0, W, 2, save);
    }

    // For a colour with exterior edges e and root partner p (zero if
    // absent), return the exterior mates of ordinary interior points.
    int mates(Bits e, int p) const {
        int m = W ^ p;
        for (Bits b = e; b; b &= b-1) m ^= edges[std::countr_zero(b)];
        return m;
    }

    // Count closures across all ten splits. A common mark costs ten.
    // See the direct comparison in WildRegroup42.lean.
    template<class Placements>
    std::array<int, 512> costs(const Placements& chosen) const {
        std::array<int, 512> cost{};
        for (int i = 0; i < 15; ++i) {
            int p = i < 9 ? 1 << i : 0;
            Bits used = chosen[i].edges;
            int n = popcount(used), m = mates(used, p);
            for (Bits b = used; b; b &= b-1) {
                int e = edges[std::countr_zero(b)];
                if (p) cost[p | e] += 10;
                if (n + bool(p) > 2)
                    for (int a = m; a; a &= a-1) cost[e | (a & -a)] += n + bool(p) - 2;
            }
            if (n == 3) cost[m | p] += 10;
            for (int t = m; t; t = (t-1) & m)
                if (popcount(unsigned(t)) == 3) ++cost[t];
        }
        return cost;
    }
};
} // namespace projection
