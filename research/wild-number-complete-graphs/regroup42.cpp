// Regrouping a score-42 start with three root doubles and at least two
// absent colours. See regroup42.md for the reduction to six rows.
#include <algorithm>
#include <array>
#include "projection.hpp"
#include <iostream>
#include <string>

namespace {
using namespace projection;
const Model model;
constexpr Bits allOdd = (Bits{1} << 40) - 1;
constexpr Bits allEdges = (Bits{1} << 36) - 1;

struct Placement { Bits marks, edges; };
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

void prepare() {
    int n = 0;
    for (int t : model.triples)
        if (popcount(unsigned(t & S)) % 2) {
            oddIndex[t] = n;
            odd[n++] = t;
        }
    require(n == 40);
    model.templates(save);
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
    auto cost = model.costs(chosen);
    int best = 10, total = 0;
    for (auto [a,b,c] : model.parts) {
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
