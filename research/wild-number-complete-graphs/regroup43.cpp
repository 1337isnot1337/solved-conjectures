// Regrouping at score 43. See regroup43.md for the reduction to
// three families of required marks and five groups of colour types.
#include "projection.hpp"
#include <algorithm>
#include <bitset>
#include <iostream>
#include <numeric>
#include <string>

namespace {
using namespace projection;
const Model model;
enum Target { Full, Four, Three };
Target target;
std::vector<int> targets;
int indexOf[512];
Bits all, inside;

struct Placement { Bits marks, edges; int excess; };
std::vector<Placement> choices[128][10];
Placement chosen[15];

// Once the root partners and any H colour have been chosen, every
// remaining mark belongs to a separate F or G colour. For a fixed
// triple, the fifteen F and forty-five G placements fit in one word.
Bits fMask[43], gMask[43], remaining[43][60];
Bits blocked[43][36], compatible[43][3][4096];

void save(char kind, int p, Bits used, const std::vector<int>& marks) {
    int price = 0;
    Bits hits = 0;
    for (int t : marks) {
        if (indexOf[t] >= 0) hits |= Bits{1} << indexOf[t];
        else if (target != Full) return;
        int n = popcount(unsigned(t & S));
        price += n == 3 ? 1 : n == 1 ? 0 : 2;
    }
    int base = kind == 'J' ? 4 : kind == 'D' ? 2 : (kind == 'O' || kind == 'I');
    require(price >= base);
    if (target == Full && price > base+1) return;
    if (p) {
        choices[int(kind)][std::countr_zero(unsigned(p))].push_back({hits, used, price-base});
    } else {
        require(popcount(hits) == 1);
        int u = std::countr_zero(hits);
        int j = popcount(fMask[u] | gMask[u]);
        require(j < 60);
        remaining[u][j] = used;
        (kind == 'F' ? fMask[u] : gMask[u]) |= Bits{1} << j;
        for (Bits b = used; b; b &= b-1)
            blocked[u][std::countr_zero(b)] |= Bits{1} << j;
    }
}

void prepare(Target pattern) {
    target = pattern;
    targets.clear();
    inside = 0;
    for (auto& a : choices) for (auto& v : a) v.clear();
    for (auto& a : blocked) std::fill_n(a, 36, 0);
    std::fill_n(fMask, 43, 0);
    std::fill_n(gMask, 43, 0);
    // S = positions 0..4, twin pair 0,1 and missing triple 2,3,4.
    for (int t : model.triples) {
        bool keep = popcount(unsigned(t & S)) % 2;
        if (target != Full) {
            if (t == 28) keep = false;
            if ((t & S) == 3 && (target == Four || t != 259)) keep = true;
            if (target == Three && t == 224) keep = true;
        }
        indexOf[t] = -1;
        if (keep) {
            indexOf[t] = int(targets.size());
            targets.push_back(t);
            if ((t & S) == t) inside |= Bits{1} << indexOf[t];
        }
    }
    require(targets.size() == (target == Full ? 40 : 43));
    all = (Bits{1} << targets.size()) - 1;
    model.templates(save);
    // H has the same marks as D but its centre can be anywhere.
    for (int i = 0; i < 9; ++i)
        for (auto r : choices['D'][i]) choices['H'][9].push_back(r);
    // For each twelve-edge piece of the used-edge mask, store all
    // candidate F,G placements avoiding the edges in that piece.
    for (unsigned u = 0; u < targets.size(); ++u)
        for (int i = 0; i < 3; ++i) {
            auto& table = compatible[u][i];
            table[0] = ~Bits{};
            for (unsigned b = 1; b < 4096; ++b)
                table[b] = table[b & (b-1)] & ~blocked[u][12*i + std::countr_zero(b)];
        }
}

// A token is the set of exterior triples blocked by one colour
// on one split. Distinct tokens of the same colour require different
// splits. Common marks are handled separately.
using Support = std::bitset<512>;
using Tokens = std::bitset<150>;
struct Covers {
    std::vector<Tokens> clauses, sameColour;
    long long nodes = 0;

    // Find 'need' disjoint covers. Each cover uses at most one token
    // of each colour. 'selected' belongs to the current cover only.
    bool search(Tokens left, Tokens selected, Tokens options, int need) {
        ++nodes;
        Tokens next;
        bool full = true;
        for (Tokens c : clauses) {
            if (int((c & left & ~selected).count()) < need-1) return false;
            if ((c & selected).any()) continue;
            auto choices = c & options;
            if (choices.none()) return false;
            if (full || choices.count() < next.count()) next = choices;
            full = false;
        }
        if (full) {
            if (need == 1) return true;
            left &= ~selected;
            return search(left, {}, left, need-1);
        }
        bool forced = selected.none() && int(next.count()) == need;
        for (unsigned i = 0; i < sameColour.size(); ++i) if (next[i]) {
            Tokens take = selected;
            take.set(i);
            if (search(left, take, options & ~sameColour[i], need)) return true;
            if (forced) break;
            options.reset(i);
        }
        return false;
    }

    // p is the root partner and m the set of exterior mates of the
    // six ordinary vertices. Keep only nonempty tokens.
    std::vector<Support> tokens(Bits used, int p, int m) const {
        std::vector<Support> result;
        int n = popcount(used);
        auto pairs = [&](int a) {
            Support s;
            for (Bits b = used; b; b &= b-1) s.set(a | model.edges[std::countr_zero(b)]);
            return s;
        };
        if (n == 1 || (n == 2 && !p)) {
            for (int t : model.triples) if ((t & m) == t) {
                if (n == 1 && t > (m ^ t)) continue;
                Support s;
                s.set(t);
                if (n == 1) s.set(m ^ t);
                result.push_back(s);
            }
        } else if (n == 3 && p) {
            Support s;
            for (int a = m; a; a &= a-1) s |= pairs(a & -a);
            result = {s, s};
        } else {
            for (int a = m; a; a &= a-1) {
                Support s = pairs(a & -a);
                if (n == 2) s.set(m ^ (a & -a));
                result.push_back(s);
            }
        }
        return result;
    }

    bool possible(int h) {
        std::array<Tokens,512> incidence{};
        Support common;
        Tokens all;
        for (int i = 0; i < 15; ++i) {
            int p = i < 9 ? 1 << i : 0;
            Bits used = chosen[i].edges;
            int m = model.mates(used, p);
            if (p) for (Bits b = used; b; b &= b-1)
                common.set(p | model.edges[std::countr_zero(b)]);
            if (popcount(used) == 3) common.set(m | p);
            Support original;
            for (Bits b = chosen[i].marks; b; b &= b-1)
                original.set(targets[std::countr_zero(b)]);
            bool removed = false;
            Tokens own;
            for (Support s : tokens(used, p, m)) {
                if (!removed && (s & original).any()) {
                    removed = true;
                    continue;
                }
                unsigned j = sameColour.size() + own.count();
                own.set(j);
                for (int t : model.triples) if (s[t]) incidence[t].set(j);
            }
            sameColour.insert(sameColour.end(), own.count(), own);
            all |= own;
        }
        for (auto [a,b,c] : model.parts)
            if (!common[a] && !common[b] && !common[c])
                clauses.push_back(incidence[a] | incidence[b] | incidence[c]);
        return search(all, {}, all, 9-h);
    }
};

struct Stats {
    long long partial = 0, complete = 0, covers = 0, nodes = 0;
    bool operator==(const Stats&) const = default;
} stats;

int h, y;
void check() {
    ++stats.complete;
    auto cost = model.costs(chosen);
    for (auto [a,b,c] : model.parts)
        if (cost[a] + cost[b] + cost[c] < 10-h) return;
    ++stats.covers;
    Covers problem;
    require(!problem.possible(h));
    stats.nodes += problem.nodes;
}

void finish(Bits marks, Bits used, int f, int g) {
    if (!marks) {
        require(!f && !g && popcount(used) == 36);
        check();
        return;
    }
    int t = -1, least = 61;
    Bits options = 0;
    for (Bits b = marks; b; b &= b-1) {
        int u = std::countr_zero(b);
        Bits free = (f ? fMask[u] : 0) | (g ? gMask[u] : 0);
        for (int i = 0; i < 3; ++i) free &= compatible[u][i][(used >> (12*i)) & 4095];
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
        chosen[15-f-g] = {Bits{1} << t, extra, 0};
        finish(marks ^ (Bits{1} << t), used | extra, f-take, g-(1-take));
    }
}

// A batch of at most 64 placements. Avoiding a set of occupied
// edges and marks is checked one byte at a time.
struct Batch {
    Bits allowed[11][256]{};
    Batch(const std::vector<Placement>& list, int start) {
        for (int i = 0; i < 11; ++i) {
            Bits bad[8]{}, full = 0;
            for (int j = start; j < std::min(int(list.size()), start+64); ++j) {
                Bits bit = Bits{1} << (j-start);
                full |= bit;
                Bits m = i < 5 ? list[j].edges >> (8*i) : list[j].marks >> (8*i-40);
                for (int k = 0; k < 8; ++k) if ((m >> k) & 1) bad[k] |= bit;
            }
            allowed[i][0] = full;
            for (unsigned r = 1; r < 256; ++r)
                allowed[i][r] = allowed[i][r & (r-1)] & ~bad[std::countr_zero(r)];
        }
    }
    Bits available(Bits edges, Bits marks) const {
        Bits v = allowed[10][marks >> 40];
        for (int i = 0; i < 5 && v; ++i) {
            v &= allowed[i][(edges >> (8*i)) & 255];
            v &= allowed[i+5][(marks >> (8*i)) & 255];
        }
        return v;
    }
};

// For the full parity family restrict to a lexicographically least
// sequence of exterior edge masks. Test only permutations preserving
// each root type, fixing the current and all previous root partners,
// and preserving all previous edge masks individually.
struct Perm {
    std::array<int,10> p;
    std::array<Bits,36> image;
    Bits move(Bits m) const {
        Bits r = 0;
        for (; m; m &= m-1) r |= image[std::countr_zero(m)];
        return r;
    }
};
std::vector<Perm> group;
std::vector<int> stabilizer[11];

void permutations(const std::string& row) {
    group.clear();
    stabilizer[0].clear();
    if (target != Full) return;
    Perm g{};
    std::iota(g.p.begin(), g.p.end(), 0);
    while (std::next_permutation(g.p.begin(), g.p.begin()+9)) {
        bool ok = true;
        for (int i = 0; i < 9; ++i)
            if (row[i] != row[g.p[i]] || (i < 5) != (g.p[i] < 5)) ok = false;
        if (!ok) continue;
        for (int i = 0; i < 36; ++i) {
            int m = 0;
            for (int a = model.edges[i]; a; a &= a-1)
                m |= 1 << g.p[std::countr_zero(unsigned(a))];
            auto j = std::find(model.edges.begin(), model.edges.end(), m);
            g.image[i] = Bits{1} << (j-model.edges.begin());
        }
        stabilizer[0].push_back(int(group.size()));
        group.push_back(g);
    }
}

bool canonical(int depth, int partner, Bits edges) {
    auto& next = stabilizer[depth+1];
    next.clear();
    for (int j : stabilizer[depth]) {
        auto& g = group[j];
        if (g.p[partner] != partner) continue;
        Bits image = g.move(edges);
        if (image < edges) return false;
        if (image == edges) next.push_back(j);
    }
    return true;
}

std::vector<Batch> batches[10];
std::vector<Placement> catalogue[10];
std::vector<int> order;
bool allowRepeat;

void first(int depth, Bits marks = 0, Bits used = 0, bool repeated = false) {
    if (depth == int(order.size())) {
        if (popcount(all ^ marks) != 6-y) return;
        ++stats.partial;
        finish(all ^ marks, used, h-y, 6-h);
        return;
    }
    int i = order[depth];
    Bits forbidden = allowRepeat && !repeated ? marks & ~inside : marks;
    for (unsigned j = 0; j < batches[i].size(); ++j) {
        Bits options = batches[i][j].available(used, forbidden);
        for (Bits b = options; b; b &= b-1) {
            auto r = catalogue[i][64*j + std::countr_zero(b)];
            Bits overlap = marks & r.marks;
            if (popcount(overlap) > 1) continue;
            if (!canonical(depth, i, r.edges)) continue;
            chosen[i] = r;
            first(depth+1, marks | r.marks, used | r.edges, repeated || overlap);
        }
    }
}

void search(std::string row) {
    int outside = int(std::count(row.begin()+5, row.end(), 'D'));
    if (target == Full && (outside < 2 || outside > 3)) return;
    if (y) row += 'H';
    permutations(row);
    allowRepeat = target == Full && outside == 2 && !y;
    order.resize(row.size());
    std::iota(order.begin(), order.end(), 0);
    for (int i : order) {
        auto& list = catalogue[i];
        list.clear();
        for (auto r : choices[int(row[i])][i]) {
            if (target == Full) {
                if ((y || allowRepeat) && r.excess) continue;
                if (i == 9 && outside + 4-popcount(r.marks) != 3) continue;
            }
            list.push_back(r);
        }
        if (list.empty()) return;
        batches[i].clear();
        for (int j = 0; j < int(list.size()); j += 64) batches[i].emplace_back(list, j);
    }
    std::stable_sort(order.begin(), order.end(), [](int i, int j) {
        return catalogue[i].size() < catalogue[j].size();
    });
    first(0);
}

void run(int roots, int internal, std::string row, Stats full) {
    h = roots;
    y = internal;
    stats = {};
    std::sort(row.begin(), row.end());
    do {
        // Put the root-partner types in sorted order within every cell
        // of interchangeable points of the target family.
        auto sorted = [&](int a, int b) {
            return std::is_sorted(row.begin()+a, row.begin()+b);
        };
        if (target == Full ? sorted(0,5) && sorted(5,9) :
            sorted(0,2) && sorted(2,5) && sorted(5,target == Four ? 9 : 8)) search(row);
    } while (std::next_permutation(row.begin(), row.end()));
    require(stats == (target == Full ? full : Stats{}));
    std::cout << target << " " << row << " " << stats.partial << " " << stats.complete
              << " " << stats.covers << " " << stats.nodes << std::endl;
}
} // namespace

int main() {
    for (Target pattern : {Full, Four, Three}) {
        prepare(pattern);
        run(1, 0, "DDDDDDIIO", {127120, 151082, 0, 0});
        run(1, 0, "CCDDDDDJO", {286256, 579718, 0, 0});
        run(1, 1, "CDDDDDDIO", {649196, 418564, 0, 0});
        run(4, 0, "CDDDDJOOO", {3292029, 86736, 12, 4416});
        run(4, 1, "DDDDDIOOO", {5408238, 28093, 0, 0});
    }
}
