// Regrouping a score-42 start with three root doubles and at least two
// absent colours. See regroup42.md for the reduction to six rows.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Bits = std::uint64_t;
using Part = std::array<int, 3>;
using std::popcount;
constexpr int W = 511, S = 31;
constexpr Bits allOdd = (Bits{1} << 40) - 1;
constexpr Bits allEdges = (Bits{1} << 36) - 1;

void require(bool ok) {
    if (!ok) throw std::logic_error("regroup42 check failed");
}

struct Placement { Bits marks, edges; };
std::vector<int> edges, triples;
std::vector<Part> parts;
std::vector<Placement> choices[128][9];
int oddIndex[512], odd[40];
Placement chosen[15];

// For each possible odd triple t, list all exterior matchings for F
// or G marking t. blocked[t][i] lists those using exterior edge i.
Bits blocked[40][36], remaining[40][60], fMask[40], gMask[40];

void save(char kind, int p, Bits used, const std::vector<int>& marks) {
    int even = 0, inside = 0;
    Bits hits = 0;
    for (int t : marks) {
        require(popcount(unsigned(t)) == 3);
        if (popcount(unsigned(t & S)) % 2) {
            hits |= Bits{1} << oddIndex[t];
            inside += (t & S) == t;
        } else ++even;
    }
    int target = kind == 'J' ? 4 : kind == 'D' ? 2 : (kind == 'O' || kind == 'I');
    if (inside + 2*even != target) return;
    require(popcount(hits) + even == int(marks.size()));
    if (p) {
        choices[int(kind)][std::countr_zero(unsigned(p))].push_back({hits, used});
    } else {
        int t = std::countr_zero(hits);
        int j = popcount(fMask[t] | gMask[t]);
        require(j < 60 && popcount(hits) == 1);
        remaining[t][j] = used;
        (kind == 'F' ? fMask[t] : gMask[t]) |= Bits{1} << j;
        for (Bits b = used; b; b &= b-1)
            blocked[t][std::countr_zero(b)] |= Bits{1} << j;
    }
}

// p is the exterior root partner, or zero for F,G. The points in m
// are paired to ordinary interior vertices, with the same notation as
// in the table in profile.md.
void generate(char kind, int p, int m, int left, int next = 0, Bits used = 0) {
    if (left) {
        for (int i = next; i < 36; ++i)
            if ((edges[i] & m) == edges[i])
                generate(kind, p, m ^ edges[i], left-1, i+1, used | (Bits{1} << i));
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

void prepare() {
    int n = 0;
    for (unsigned t = 0; t <= W; ++t) {
        if (popcount(t) == 2) edges.push_back(t);
        if (popcount(t) == 3) {
            triples.push_back(t);
            if (popcount(unsigned(t & S)) % 2) {
                oddIndex[t] = n;
                odd[n++] = t;
            }
        }
    }
    for (int a : triples) for (int b : triples)
        if (a < b && !(a & b) && b < (W ^ a ^ b)) parts.push_back({a, b, W ^ a ^ b});
    require(edges.size() == 36 && triples.size() == 84 && parts.size() == 280 && n == 40);
    for (int p = 1; p <= W; p *= 2) {
        for (char c : std::string("OICDJ"))
            generate(c, p, W ^ p, c == 'O' ? 1 : (c == 'I' || c == 'C') ? 2 : 3);
    }
    generate('F', 0, W, 3);
    generate('G', 0, W, 2);
    for (int t = 0; t < 40; ++t) {
        bool mixed = (odd[t] & S) != odd[t];
        require(popcount(fMask[t]) == 15*mixed && popcount(gMask[t]) == 45*mixed);
    }
}

struct Stats {
    long long partial = 0, complete = 0;
    int worst = 0, minimum = 280*7;
    bool operator==(const Stats&) const = default;
} stats;

// For each exterior triple count closures with an ordinary interior
// triple, including all ten splits. A common mark rules it out entirely.
void check() {
    ++stats.complete;
    int cost[512]{};
    for (int i = 0; i < 15; ++i) {
        int p = i < 9 ? 1 << i : 0;
        Bits used = chosen[i].edges;
        int n = popcount(used), m = W ^ p;
        for (Bits b = used; b; b &= b-1) {
            int e = edges[std::countr_zero(b)];
            if (p) cost[p | e] += 10;
            m ^= e;
        }
        if (n == 3) cost[m | p] += 10;
        if (n < 3 || !p)
            for (int t = m; t; t = (t-1) & m)
                if (popcount(unsigned(t)) == 3) ++cost[t];
        if ((n == 2 && p) || n == 3)
            for (Bits b = used; b; b &= b-1) {
                int e = edges[std::countr_zero(b)];
                for (int a = m; a; a &= a-1) cost[e | (a & -a)] += n == 3 && p ? 2 : 1;
            }
    }
    int best = 10, total = 0;
    for (auto [a,b,c] : parts) {
        int v = cost[a]+cost[b]+cost[c];
        best = std::min(best, v);
        total += std::max(0, 7-v);
    }
    require(best < 7);
    stats.worst = std::max(stats.worst, best);
    stats.minimum = std::min(stats.minimum, total);
}

// Each of the last six colours must cover one remaining odd triple.
// Use the triple with fewest matching choices after removing used edges.
void finish(Bits marks, Bits used, int f, int g) {
    if (!marks) {
        require(!f && !g && used == allEdges);
        check();
        return;
    }
    int t = -1, least = 61;
    Bits options = 0;
    for (Bits b = marks; b; b &= b-1) {
        int u = std::countr_zero(b);
        Bits free = (f ? fMask[u] : 0) | (g ? gMask[u] : 0);
        for (Bits e = used; e && free; e &= e-1) free &= ~blocked[u][std::countr_zero(e)];
        if (!free) return;
        if (popcount(free) < least) {
            least = popcount(free);
            options = free;
            t = u;
        }
    }
    for (Bits b = options; b; b &= b-1) {
        Bits extra = remaining[t][std::countr_zero(b)];
        int take = int(bool((b & -b) & fMask[t]));
        chosen[15-f-g].edges = extra;
        finish(marks ^ (Bits{1} << t), used | extra, f-take, g-(1-take));
    }
}

void first(const std::string& row, const std::array<int,9>& order, int depth,
           Bits marks = 0, Bits used = 0) {
    if (depth == 9) {
        ++stats.partial;
        require(popcount(marks) == 34 && popcount(used) == 21);
        finish(allOdd ^ marks, used, 3, 3);
        return;
    }
    int i = order[depth];
    for (auto p : choices[int(row[i])][i]) if (!(p.marks & marks) && !(p.edges & used)) {
        chosen[i] = p;
        first(row, order, depth+1, marks | p.marks, used | p.edges);
    }
}
} // namespace

int main() {
    prepare();
    struct Row { std::string sequence; Stats expected; };
    for (auto [row, expected] : {
            Row{"DDDIIDDOO", {}},
            Row{"DDDOIDDIO", {6288, 0}},
            Row{"DDDOODDII", {492384, 34272, 4, 36}},
            Row{"JDDCCDDOO", {}},
            Row{"JDDOCDDCO", {}},
            Row{"JDDOODDCC", {2642552, 858704, 6, 6}}}) {
        stats = {};
        std::array<int,9> order{0,1,2,3,4,5,6,7,8};
        std::stable_sort(order.begin(), order.end(), [&](int i, int j) {
            return choices[int(row[i])][i].size() < choices[int(row[j])][j].size();
        });
        first(row, order, 0);
        require(stats == expected);
        std::cout << row << " " << stats.partial << " " << stats.complete;
        if (stats.complete) std::cout << " " << stats.worst << " " << stats.minimum;
        std::cout << std::endl;
    }
}
