// Four unbalanced doubles. For score 44 see regroup44.md.
// The --higher mode reads the targets supplied by regroup46.py.
// Adapts the matching templates, F/G completion and token lists from
// regroup43.cpp. Search the required-mark masks before their edge variants.
#include "projection.hpp"
#include <algorithm>
#include <bitset>
#include <iostream>
#include <map>
#include <numeric>
#include <string>

namespace {
using namespace projection;
const Model model;
// Each pattern toggles the listed triples in the odd family on S=01234.
// Cell endpoints specify consecutive interchangeable groups, starting at 0.
struct Target {
    std::string name;
    std::vector<std::string> toggle;
    std::vector<int> cells;
};
const Target patterns[] = {
    {"Full", {}, {5,9}},
    {"Four", {"234","015","016","017","018"}, {2,5,9}},
    {"Three", {"234","015","016","017","567"}, {2,5,8,9}},
    {"Pair", {"378","478","015","025","125","016","026","126"}, {3,5,7,9}},
    {"Left", {"012","013","245","345","246","346","567","568"}, {2,4,5,7,9}},
    {"Right", {"012","034","125","345","126","346","567","568"}, {1,3,5,7,9}}
};
bool full;
std::vector<int> targets;
int indexOf[512];
Bits all, inside, odd;
int score = 44, cell[9];
bool priced() { return full || score > 44; }
int sizes[128], slack;

struct Placement { Bits marks, edges; int excess; };
std::vector<Placement> choices[128][10];
Placement chosen[15];

// Once the root partners and any H colour have been chosen, every
// remaining mark belongs to a separate F or G colour. For a fixed
// triple, the fifteen F and forty-five G placements fit in one word.
Bits fMask[46], gMask[46], remaining[46][60];
Bits blocked[46][36], compatible[46][3][4096];

void save(char kind, int p, Bits used, const std::vector<int>& marks) {
    int price = 0;
    Bits hits = 0;
    for (int t : marks) {
        if (indexOf[t] >= 0) hits |= Bits{1} << indexOf[t];
        int n = popcount(unsigned(t & S));
        price += n == 3 ? 1 : n == 1 ? 0 : 2;
    }
    int base = kind == 'J' ? 4 : kind == 'D' ? 2 : (kind == 'O' || kind == 'I');
    require(price >= base);
    if (full && price > base+score-42) return;
    sizes[int(kind)] = int(marks.size());
    if (int(marks.size()) - popcount(hits) > slack) return;
    if (!p && !hits) return;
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

void prepare(const Target& pattern) {
    full = pattern.toggle.empty();
    targets.clear();
    inside = odd = 0;
    for (auto& a : choices) for (auto& v : a) v.clear();
    for (auto& a : blocked) std::fill_n(a, 36, 0);
    std::fill_n(fMask, 46, 0);
    std::fill_n(gMask, 46, 0);
    std::bitset<512> family;
    for (int t : model.triples) if (popcount(unsigned(t & S)) % 2) family.set(t);
    for (auto& word : pattern.toggle) {
        int t = 0;
        for (char c : word) t |= 1 << (c-'0');
        require(popcount(unsigned(t)) == 3);
        family.flip(t);
    }
    // Check every transposition used to sort partner types.
    int begin = 0;
    for (int end : pattern.cells) {
        require(begin < end && end <= 9 && !(begin < 5 && 5 < end));
        for (int i = begin; i < end; ++i) cell[i] = end;
        for (int i = begin; i+1 < end; ++i)
            for (int t : model.triples)
                if (popcount(unsigned(t & (3 << i))) == 1)
                    require(family[t] == family[t ^ (3 << i)]);
        begin = end;
    }
    require(begin == 9 && family.count() <= unsigned(score));
    for (int t : model.triples) {
        indexOf[t] = -1;
        if (family[t]) {
            indexOf[t] = int(targets.size());
            targets.push_back(t);
            if (popcount(unsigned(t & S)) % 2) odd |= Bits{1} << indexOf[t];
            if ((t & S) == t) inside |= Bits{1} << indexOf[t];
        }
    }
    slack = score - int(targets.size());
    require(slack >= 0 && targets.size() >= 40);
    all = (Bits{1} << targets.size()) - 1;
    model.templates(save);
    // H has the same marks as D but its centre can be anywhere.
    for (int i = 0; i < 9; ++i)
        for (auto r : choices['D'][i]) choices['H'][9].push_back(r);
    sizes['H'] = sizes['D'];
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

    using FourLists = std::array<Tokens,4>;
    using CoverMask = std::bitset<280>;
    using Demands = std::array<CoverMask,4>;
    std::array<CoverMask,150> hit{};
    std::array<int,150> weight{};

    // Give each of four covers one entry for the shortest clause first,
    // ordered by its least selected entry there. Then branch on the
    // unhit (cover, clause) pair with the fewest possible entries.
    bool search(FourLists options, Demands demand, std::array<int,4> budget, int depth) {
        ++nodes;
        Tokens least;
        int row = -1, size = 151;
        if (depth < 4) {
            row = depth;
            least = options[row] & clauses[0];
        } else {
            for (int r = 0; r < 4; ++r) {
                if (demand[r].none()) continue;
                for (unsigned i = 0; i < clauses.size(); ++i) if (demand[r][i]) {
                    auto choices = options[r] & clauses[i];
                    int n = int(choices.count());
                    if (!n) return false;
                    if (n < size) {
                        size = n;
                        least = choices;
                        row = r;
                    }
                }
                if (size == 1) break;
            }
            if (row < 0) return true;
        }
        for (unsigned j = 0; j < sameColour.size(); ++j) if (least[j]) {
            if (depth < 4 && int(least.count()) < 4-depth) break;
            options[row].reset(j);
            if (weight[j] <= budget[row]) {
                auto next = options;
                for (auto& o : next) o.reset(j);
                next[row] &= ~sameColour[j];
                auto after = demand;
                after[row] &= ~hit[j];
                auto left = budget;
                left[row] -= weight[j];
                if (search(next, after, left, depth+1)) return true;
            }
            if (depth < 4) {
                least.reset(j);
                for (int r = row+1; r < 4; ++r) options[r].reset(j);
            }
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

    bool possible(int cap) {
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
                auto j = sameColour.size() + own.count();
                require(j < weight.size());
                weight[j] = popcount(used) - 2 + int(p != 0);
                own.set(j);
                for (int t : model.triples) if (s[t]) incidence[t].set(j);
            }
            sameColour.insert(sameColour.end(), own.count(), own);
            all |= own;
        }
        for (auto [a,b,c] : model.parts)
            if (!common[a] && !common[b] && !common[c])
                clauses.push_back(incidence[a] | incidence[b] | incidence[c]);
        if (clauses.empty()) return true;
        std::stable_sort(clauses.begin(), clauses.end(), [](Tokens a, Tokens b) {
            return a.count() < b.count();
        });
        Demands demand{};
        for (unsigned i = 0; i < clauses.size(); ++i) {
            for (auto& d : demand) d.set(i);
            for (unsigned j = 0; j < sameColour.size(); ++j)
                if (clauses[i][j]) hit[j].set(i);
        }
        return search({all, all, all, all}, demand, {cap, cap, cap, cap}, 0);
    }
};

struct Stats {
    long long partial = 0, complete = 0, covers = 0, residual = 0, nodes = 0;
    bool operator==(const Stats&) const = default;
} stats;

int h, y;
void check() {
    ++stats.complete;
    auto cost = model.costs(chosen);
    // Sum the guaranteed completions over exterior partitions. Stop
    // once we have the required number for this row.
    int needed = h != 2 ? 1 : y == 2 ? 32 : y == 1 ? 31 : 16;
    for (auto [a,b,c] : model.parts) {
        needed -= std::max(0, 10-h-cost[a]-cost[b]-cost[c]);
        if (needed <= 0) return;
    }
    ++stats.covers;
    require(h == 5);
    Covers problem;
    // Forty is more than the total number of ordinary edges. With
    // this cap the first search is the unweighted disjoint-cover test.
    if (problem.possible(40)) {
        ++stats.residual;
        Covers weighted;
        require(!weighted.possible(6));
        stats.nodes += weighted.nodes;
    }
    stats.nodes += problem.nodes;
}

void finish(Bits marks, Bits used, int f, int g) {
    if (!marks) {
        // Spare colours can supply arbitrary marks. Enumerate matchings
        // of the required sizes in the remaining graph, fixing F before G.
        if (f+g > 1) {
            Bits extra = ((Bits{1} << 36) - 1) ^ used;
            int n = f ? 3 : 2;
            for (Bits s = extra; s; s = (s-1) & extra) {
                if (popcount(s) != n) continue;
                int ends = 0;
                for (Bits b = s; b; b &= b-1) ends |= model.edges[std::countr_zero(b)];
                if (popcount(unsigned(ends)) != 2*n) continue;
                chosen[15-f-g] = {0, s, 0};
                finish(0, used | s, f-(n == 3), g-(n == 2));
            }
            return;
        }
        if (f+g) {
            // One F or G may have no required mark left to supply.
            // Its edges are then forced. Forget its original mark.
            require(f+g == 1);
            Bits extra = ((Bits{1} << 36) - 1) ^ used;
            require(popcount(extra) == 3*f + 2*g);
            int ends = 0;
            for (Bits b = extra; b; b &= b-1) {
                int e = model.edges[std::countr_zero(b)];
                if (ends & e) return;
                ends |= e;
            }
            chosen[14] = {0, extra, 0};
        } else require(popcount(used) == 36);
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

// For priced targets compare the sequence of required masks to relabelled
// sequences. Partner positions move with their points. H labels stay fixed.
struct Perm {
    std::array<int,11> inv;
    std::array<int,11> p;
    std::array<Bits,46> image;
    Bits move(Bits m) const {
        Bits r = 0;
        for (; m; m &= m-1) r |= image[std::countr_zero(m)];
        return r;
    }
};
std::vector<Perm> group;
std::vector<int> stabilizer[12];

void permutations(const std::string& row) {
    group.clear();
    stabilizer[0].clear();
    if (!priced()) return;
    Perm g{};
    std::iota(g.p.begin(), g.p.end(), 0);
    while (std::next_permutation(g.p.begin(), g.p.begin()+9)) {
        bool ok = true;
        for (int i = 0; i < 9; ++i)
            if (row[i] != row[g.p[i]] || cell[i] != cell[g.p[i]]) ok = false;
        if (!ok) continue;
        for (int i = 0; i < int(targets.size()); ++i) {
            int m = 0;
            for (int a = targets[i]; a; a &= a-1)
                m |= 1 << g.p[std::countr_zero(unsigned(a))];
            require(indexOf[m] >= 0);
            g.image[i] = Bits{1} << indexOf[m];
        }
        for (int i = 0; i < 11; ++i) g.inv[g.p[i]] = i;
        stabilizer[0].push_back(int(group.size()));
        group.push_back(g);
    }
}

int rankPos[11], startPos[11];
std::vector<int> order;
int unavoidable[12];

// At the start of a block take the permutations fixing the entire
// preceding sequence. Within a block compare up to the first unknown.
bool canonical(int depth) {
    auto& next = stabilizer[depth+1];
    next.clear();
    int start = startPos[depth];
    for (int j : stabilizer[start]) {
        const auto& g = group[j];
        bool tie = true;
        for (int p = start; p <= depth; ++p) {
            int i = order[p], old = g.inv[i];
            if (rankPos[old] > depth) { tie = false; break; }
            Bits image = g.move(chosen[old].marks);
            if (image < chosen[i].marks) return false;
            if (image > chosen[i].marks) { tie = false; break; }
        }
        if (tie) next.push_back(j);
    }
    return true;
}

std::vector<Batch> batches[11];
std::vector<Placement> catalogue[11];
std::vector<std::vector<Bits>> variants[11];
const std::vector<Bits>* variantsChosen[11];

// Expand the grouped placements to their edge choices in reverse order.
void expand(int n, const Bits marks, Bits used) {
    if (!n) {
        ++stats.partial;
        finish(marks, used, h-y, 6-h);
        return;
    }
    int i = order[n-1];
    for (Bits e : *variantsChosen[i]) if (!(e & used)) {
        chosen[i].edges = e;
        expand(n-1, marks, used | e);
    }
}

// Track unweighted misses for every target, plus the cost of deviations
// from parity-price equality for Full and every score above 44.
void first(const std::string& row, int depth, Bits marks, Bits used, int waste, int room) {
    if (depth == int(order.size())) {
        if (popcount(all ^ marks) > 6-y) return;
        expand(depth, all ^ marks, 0);
        return;
    }
    int i = order[depth];
    Bits forbidden = 0;
    if (room == 1) forbidden = marks & odd & ~inside;
    if (priced() && !room) forbidden = marks & odd;
    if (!waste) forbidden = marks;
    for (unsigned j = 0; j < batches[i].size(); ++j) {
        Bits options = batches[i][j].available(used, forbidden);
        for (Bits b = options; b; b &= b-1) {
            unsigned k = 64*j + std::countr_zero(b);
            auto r = catalogue[i][k];
            Bits overlap = marks & r.marks;
            int lost = sizes[int(row[i])] - popcount(r.marks ^ overlap);
            if (lost + unavoidable[depth+1] > waste) continue;
            Bits repeated = overlap & odd;
            int penalty = priced() ? r.excess + popcount(repeated) + popcount(repeated & ~inside) : 0;
            if (penalty > room) continue;
            if (i == 10 && chosen[9].marks > r.marks) continue;
            chosen[i] = r;
            if (!canonical(depth)) continue;
            variantsChosen[i] = &variants[i][k];
            first(row, depth+1, marks | r.marks, used | r.edges, waste-lost, room-penalty);
        }
    }
}

void search(std::string row) {
    int room = priced() ? score + 28 - y - popcount(odd) - popcount(odd & ~inside) : 0;
    row += std::string(y, 'H');
    permutations(row);

    order.resize(row.size());
    std::iota(order.begin(), order.end(), 0);
    for (int i : order) {
        auto& list = catalogue[i];
        list.clear();
        variants[i].clear();
        std::map<std::pair<Bits,int>,std::vector<Bits>> groups;
        for (auto r : choices[int(row[i])][std::min(i, 9)]) {
            if (priced() && r.excess > room) continue;
            groups[{r.marks, r.excess}].push_back(r.edges);
        }
        for (auto& [key, edges] : groups) {
            Bits common = edges.front();
            for (auto e : edges) common &= e;
            variants[i].push_back(std::move(edges));
            list.push_back({key.first, common, key.second});
        }
        if (list.empty()) return;
        batches[i].clear();
        for (int j = 0; j < int(list.size()); j += 64) batches[i].emplace_back(list, j);
    }
    std::stable_sort(order.begin(), order.end(), [](int i, int j) {
        return catalogue[i].size() < catalogue[j].size();
    });
    for (int i = 0; i < int(order.size()); ++i) {
        int u = order[i], v = i ? order[i-1] : u;
        rankPos[u] = i;
        bool same = i && u < 9 && row[u] == row[v] && (u < 5) == (v < 5);
        startPos[i] = same ? startPos[i-1] : i;
    }
    // Even ignoring repetitions, each remaining colour loses at least
    // its minimum number of marks outside the target.
    unavoidable[order.size()] = 0;
    for (int j = int(order.size())-1; j >= 0; --j) {
        int i = order[j], hits = 0;
        for (auto r : catalogue[i]) hits = std::max(hits, popcount(r.marks));
        unavoidable[j] = unavoidable[j+1] + sizes[int(row[i])] - hits;
    }
    if (y == 2) require(rankPos[9] < rankPos[10]);
    first(row, 0, 0, 0, slack, room);
}

void run(const Target& pattern, int roots, int internal, std::string row, Stats expected) {
    h = roots;
    y = internal;
    stats = {};
    std::sort(row.begin(), row.end());
    do {
        int begin = 0;
        bool sorted = true;
        for (int end : pattern.cells) {
            if (!std::is_sorted(row.begin()+begin, row.begin()+end)) sorted = false;
            begin = end;
        }
        if (sorted) search(row);
    } while (std::next_permutation(row.begin(), row.end()));
    std::cout << pattern.name << " " << row << " " << stats.partial << " " << stats.complete
              << " " << stats.covers << " " << stats.residual << " " << stats.nodes << std::endl;
    if (score == 44) require(stats == expected);
    else require(stats.covers == 0);
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--higher") {
        // Each record specifies score, name, cell endpoints and toggled triples.
        while (std::cin >> score) {
            require(score == 45 || score == 46);
            Target p;
            std::string cells;
            int n;
            require(bool(std::cin >> p.name >> cells >> n) && 0 <= n && n <= 84);
            for (char c : cells) p.cells.push_back(c-'0');
            p.toggle.resize(n);
            for (auto& t : p.toggle)
                require(bool(std::cin >> t) && t.size() == 3 &&
                        t.find_first_not_of("012345678") == std::string::npos);
            prepare(p);
            if (score == 45) {
                run(p, 0, 0, "CDDDDDDJO", {});
                run(p, 3, 0, "DDDDDJOOO", {});
                run(p, 3, 2, "DDDDDDOOO", {});
            } else run(p, 1, 0, "DDDDDDJOO", {});
        }
        require(std::cin.eof());
        return 0;
    }
    require(argc == 1);
    const Stats counts[6][5] = {
        {{6129188,589706}, {3447000,760858}, {4882033,6264827},
         {9157114,7296,234,0,2643401}, {14337002,56729,1881,3,13712787}},
        {{}, {}, {24240,3504}, {}, {6696}},
        {{}, {}, {24240}, {}, {6696}},
        {{}, {}, {3552,6072}, {3508800}, {}},
        {}, {}
    };
    for (int i = 0; i < 6; ++i) {
        const auto& p = patterns[i];
        prepare(p);
        run(p, 2, 2, "CDDDDDDOO", counts[i][0]);
        run(p, 2, 1, "DDDDDDIOO", counts[i][1]);
        run(p, 2, 0, "CDDDDDJOO", counts[i][2]);
        run(p, 5, 2, "DDDDDOOOO", counts[i][3]);
        run(p, 5, 0, "DDDDJOOOO", counts[i][4]);
    }
}
