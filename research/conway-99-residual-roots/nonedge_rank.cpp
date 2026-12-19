// C++20 exhaustive rank test for two nonadjacent stars. Use nonedge_rank.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include "contact_cover.hpp"

using std::array;
using std::vector;
using Graph = array<uint32_t, 28>;
using Word = array<int, 26>;
using Pair = array<int, 2>;
using Histogram = array<int, 7>;
using EdgeList = vector<Pair>;
static long long bases, charts, singular, lines, sums_ok, rows_ok, covers;
static int max_nullity;

static bool adjacent(const Graph& g, int i, int j) { return (g[i] >> j) & 1; }
static int missing(const Graph& g, int i, int j) {
    return 2 - adjacent(g, i, j) - std::popcount(g[i] & g[j]);
}

static EdgeList labels(const Graph& g, int start) {
    EdgeList pairs;
    for (int i = start; i < start+12; ++i)
        for (int j = i+1; j < 26; ++j) {
            if (j >= start+12 && j < 24) continue;
            if (missing(g, i, j) == 1) pairs.push_back({i, j});
        }
    assert(pairs.size() == 71);
    return pairs;
}

// Can a multiset of residues be paired with the required histogram of sums?
static bool pairable(Histogram& count, Histogram& sums) {
    int target = -1, best = 8;
    for (int s = 0; s < 7; ++s) if (sums[s]) {
        int total = 0, types = 0;
        for (int i = 0; i < 7; ++i) {
            int j = (s+7-i)%7;
            if (i > j) continue;
            int m = i == j ? count[i]/2 : std::min(count[i], count[j]);
            total += m;
            types += m > 0;
        }
        if (total < sums[s]) return false;
        if (types < best) { target = s; best = types; }
    }
    if (target < 0) return true;
    --sums[target];
    for (int i = 0; i < 7; ++i) {
        int j = (target+7-i)%7;
        if (i > j || !count[i] || count[j] < 1+(i == j)) continue;
        --count[i]; --count[j];
        if (pairable(count, sums)) return true;
        ++count[i]; ++count[j];
    }
    ++sums[target];
    return false;
}

static bool row_ok(const Graph& g, const Word& z, int t, int x) {
    const int side = x/12*12;
    Histogram count{}, sums{};
    for (int i = 12-side; i < 24-side; ++i)
        count[z[i]] += missing(g, x, i);
    for (int i = 24; i < 26; ++i)
        if (missing(g, x, i) == 1 && --count[(14+t-z[x]-z[i])%7] < 0) return false;
    for (int i = side; i < side+12; ++i)
        if (i != x && missing(g, x, i) == 1) ++sums[(14+t-z[x]-z[i])%7];
    return pairable(count, sums);
}

// Quantities 0..70 and 71..141 use each label once. Quantities 142..285
// count contacts of each cross pair. Selecting an option uses up both
// its labels, so it cannot be used twice even in a quota-two row.
struct Cover : ContactCover<286, 6> {
    Cover(const Graph& g, const Word& z, int t, const EdgeList& X, const EdgeList& Y) {
        need.fill(1);
        auto idx = [](int x, int y) { return 142 + 12*x + y-12; };
        for (int x = 0; x < 12; ++x)
            for (int y = 12; y < 24; ++y) need[idx(x,y)] = missing(g,x,y);
        for (int i = 0; i < 71; ++i) for (int j = 0; j < 71; ++j) {
            auto [a,b] = X[i];
            auto [c,d] = Y[j];
            if (std::max(23,b) != std::max(23,d)) continue;
            if ((z[a]+z[b]+z[c]+(d<24 ? z[d] : 0))%7 != t) continue;
            uint32_t mask = (1u<<a) | (1u<<b) | (1u<<c) | (1u<<d);
            bool good = true;
            for (int k = 0; k < 26; ++k)
                if (std::popcount(g[k]&mask) + int((mask>>k)&1) > 2) good = false;
            if (!good) continue;
            Option opt{b<24 ? 6 : 3, {i, 71+j, idx(a,c), idx(a,d), idx(b,c), idx(b,d)}};
            add(opt);
        }
    }
};

static void test(const Graph& g, const Word& z, const EdgeList& X, const EdgeList& Y) {
    ++lines;
    int t = 4*std::accumulate(z.begin(), z.end(), 0)%7;
    for (int i = 0; i < 28; ++i) {
        int s = 0;
        for (uint32_t v = g[i]&((1u<<26)-1); v; v &= v-1) s += z[std::countr_zero(v)];
        assert(s%7 == (t + (i<26 ? 3*z[i] : 0))%7);
    }
    array<Histogram, 3> freq{};
    for (auto [a,b] : X) ++freq[std::max(0,b-23)][(z[a]+z[b])%7];
    for (auto [a,b] : Y) --freq[std::max(0,b-23)][(14+t-z[a]-(b<24 ? z[b] : 0))%7];
    for (const auto& hist : freq) for (int f : hist) if (f) return;
    ++sums_ok;
    for (int i = 0; i < 12; ++i)
        if (!row_ok(g,z,t,i) || !row_ok(g,z,t,i+12)) return;
    ++rows_ok;
    if (Cover(g,z,t,X,Y).run()) ++covers;
}

// Ordinary elimination on 3I-D+4J modulo seven. A projective line is
// represented by making its last nonzero free variable one.
static void analyze(const Graph& g) {
    ++charts;
    using Row = array<uint8_t, 26>;
    array<Row, 26> m{};
    array<int, 26> pivots{}, free{};
    for (int i = 0; i < 26; ++i) for (int j = 0; j < 26; ++j)
        if (i != j) m[i][j] = 4 - adjacent(g,i,j);
    int rank = 0, d = 0;
    for (int j = 0; j < 26; ++j) {
        int p = rank;
        while (p < 26 && !m[p][j]) ++p;
        if (p == 26) { free[d++] = j; continue; }
        std::swap(m[p], m[rank]);
        constexpr int inv[7]{0,1,4,5,2,3,6};
        int scale = inv[m[rank][j]];
        for (auto& v : m[rank]) v = v*scale%7;
        for (int i = rank+1; i < 26; ++i) if (int u = m[i][j]) {
            for (int k = 0; k < 26; ++k)
                m[i][k] = (m[i][k] + (7-u)*m[rank][k])%7;
        }
        pivots[rank++] = j;
    }
    if (!d) return;
    ++singular;
    max_nullity = std::max(max_nullity,d);
    auto X = labels(g,0), Y = labels(g,12);
    Word z{};
    auto enumerate = [&](auto& enumerate, int k) -> void {
        if (k == 0) {
            for (int i = rank-1; i >= 0; --i) {
                int s = 0;
                for (int j = pivots[i]+1; j < 26; ++j) s += z[j]*m[i][j];
                z[pivots[i]] = (7-s%7)%7;
            }
            test(g,z,X,Y);
        } else {
            for (int i = 0; i < 7; ++i) {
                z[free[k-1]] = i;
                enumerate(enumerate,k-1);
            }
        }
    };
    for (int j = 0; j < d; ++j) {
        z[free[j]] = 1;
        enumerate(enumerate,j);
    }
}

static void match(Graph& g, int i) {
    while (i < 24 && (i%12 < 2 || std::popcount(g[i]) == 4)) ++i;
    if (i == 24) { analyze(g); return; }
    for (int j = i+1; j < i/12*12+12; ++j) {
        if (std::popcount(g[j]) == 4 || std::popcount(g[i]&g[j]) != 1) continue;
        g[i] |= 1u<<j; g[j] |= 1u<<i;
        match(g,i+1);
        g[i] ^= 1u<<j; g[j] ^= 1u<<i;
    }
}

int main() {
    int n;
    while (std::cin >> n) {
        Graph g{};
        for (int j = 0; j < n; ++j) {
            int a,b; std::cin >> a >> b;
            g[a] |= 1u<<b; g[b] |= 1u<<a;
        }
        ++bases;
        match(g,0);
    }
    std::cout << bases << ' ' << charts << ' ' << singular << ' ' << max_nullity
              << ' ' << lines << ' ' << sums_ok << ' ' << rows_ok << ' ' << covers << '\n';
    return covers != 0;
}
