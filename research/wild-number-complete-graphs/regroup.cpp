// One legal split avoids every 27-triple star. See regroup.md for coverage.
// Positions 0,...,6 are the root and the six ordinary points. Each colour
// has zero, one or two internal edges, represented by their endpoint bits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using std::array;
using std::countr_zero;
using std::popcount;
using std::vector;
constexpr unsigned ordinary = 126, inside = 127;
constexpr int external = 7;
array<unsigned, 15> edges;
array<unsigned, 6> chords;
array<unsigned, 10> splits;
vector<array<int, 7>> permutations;
int h;
struct Totals {
    long long labelled, retained, representatives, patterns, individual, nodes;
    bool operator==(const Totals &) const = default;
};
Totals counts;

void require(bool ok) {
    if (!ok) throw std::logic_error("regrouping check failed");
}

// A colour contributes forced triples on the exterior mates of three
// interior points or fans made of a single mate and an exterior edge.
struct Marks {
    unsigned singles = 0;
    int degree[8]{}, common[8][8]{};
    void add(unsigned mates) {
        require(popcount(mates) == 1 || popcount(mates) == 3);
        if (popcount(mates) == 1) singles |= mates;
        else for (int p = 0; p < 7; ++p) if (mates >> p & 1) {
            ++degree[p];
            for (int q = 0; q < 7; ++q) common[p][q] += mates >> q & 1;
        }
    }
};
struct Colour {
    unsigned free;
    int pairs;
    Marks marks[10];
};
Colour palette[15];

void setColour(int c, unsigned e = 0, unsigned f = 0) {
    auto &colour = palette[c];
    colour.free = inside ^ e ^ f;
    colour.pairs = 1 + (e != 0) + (f != 0);
    for (int i = 0; i < 10; ++i) {
        auto &m = colour.marks[i];
        m = {};
        if (f) m.add(colour.free);  // the complementary six are paired
        for (unsigned b : {1u, splits[i], ordinary ^ splits[i]}) {
            if ((e & b) && (e & b) != e) continue;
            if ((f & b) && (f & b) != f) continue;
            unsigned mates = b & colour.free;
            if (mates) m.add(mates);  // only queried on legal cuts
        }
        m.degree[external] = popcount(m.singles);
        for (int p = 0; p < 7; ++p) if (m.singles >> p & 1) {
            m.degree[p] += colour.pairs;
            m.common[p][external] = m.common[external][p] = 1;
        }
    }
}

struct Centre {
    array<std::uint8_t, 15> partner;
    int cut, degree;
};
using List = vector<Centre>;

// partner[c] is either an interior point or 'external'. Each interior
// point occurs once. The suffix maximum on the remaining points is exact.
List choices(int cut) {
    int best[16][128];
    for (int mask = 0; mask < 128; ++mask) best[15][mask] = mask ? -100 : 0;
    for (int c = 14; c >= 0; --c) {
        const auto &m = palette[c].marks[cut];
        for (int mask = 0; mask < 128; ++mask) {
            int b = best[c+1][mask] + m.degree[external];
            for (unsigned r = mask & palette[c].free; r; r &= r-1) {
                int x = countr_zero(r);
                b = std::max(b, best[c+1][mask ^ (1 << x)] + m.degree[x]);
            }
            best[c][mask] = b;
        }
    }
    List result;
    Centre row{{}, cut, 0};
    auto visit = [&](auto &&self, int c, unsigned mask, int d) -> void {
        if (d + best[c][mask] < 27) return;
        if (c == 15) {
            require(!mask);
            row.degree = d;
            result.push_back(row);
            return;
        }
        const auto &m = palette[c].marks[cut];
        row.partner[c] = external;
        self(self, c+1, mask, d + m.degree[external]);
        for (unsigned r = mask & palette[c].free; r; r &= r-1) {
            int x = countr_zero(r);
            row.partner[c] = x;
            self(self, c+1, mask ^ (1u << x), d + m.degree[x]);
        }
    };
    visit(visit, 0, inside, 0);
    return result;
}

// Distinct proposed centres. Six of the seven triples through them must
// occur for each split. At least twenty marks at each centre avoid the other.
unsigned joining(const Centre &a, const Centre &b) {
    int x = 0, y = 0;
    unsigned candidates = 0, forced = 0;
    for (int c = 0; c < 15; ++c) {
        int p = a.partner[c], q = b.partner[c];
        if (p == q) {
            if (p != external) return 0;
            candidates |= 1u << c;
            if (palette[c].pairs == 1) forced |= 1u << c;
        } else {
            x += palette[c].marks[a.cut].common[p][q];
            y += palette[c].marks[b.cut].common[p][q];
        }
    }
    if (popcount(forced) > 1) return 0;
    if (forced) candidates = forced;
    unsigned result = 0;
    for (unsigned r = candidates; r; r &= r-1) {
        int c = countr_zero(r);
        int u = x + popcount(palette[c].marks[a.cut].singles);
        int v = y + popcount(palette[c].marks[b.cut].singles);
        if (u >= 6 && v >= 6 && u <= a.degree - 20 && v <= b.degree - 20)
            result |= 1u << c;
    }
    return result;
}

array<Centre, 10> chosen;
struct Edge { int i, j; unsigned allowed; };

bool simultaneous(int size) {
    if (size < 2) return true;
    int id[10], index[10], n = 0;
    for (int i = 0; i < size; ++i) {
        int p = 0;
        while (p < n && chosen[i].partner != chosen[id[p]].partner) ++p;
        if (p == n) id[n++] = i;
        index[i] = p;
    }
    if (n > 9) return false;
    int need[15]{};
    for (int c = 0; c < 15; ++c) {
        int used = 0;
        for (int p = 0; p < n; ++p) used += chosen[id[p]].partner[c] == external;
        if (used > 2*palette[c].pairs) return false;
        need[c] = used - palette[c].pairs;
    }
    unsigned allowed[10][10];
    for (auto &row : allowed) std::fill_n(row, 10, 32767u);
    for (int i = 0; i < size; ++i) for (int j = 0; j < i; ++j) {
        int p = index[i], q = index[j];
        if (p == q) continue;
        unsigned mask = allowed[p][q] & joining(chosen[i], chosen[j]);
        if (!mask) return false;
        allowed[p][q] = allowed[q][p] = mask;
    }

    // For repeated centres combine the common occurrences and every
    // exterior edge used with that centre by at least one of its splits.
    for (int p = 0; p < n; ++p) {
        const auto &a = chosen[id[p]].partner;
        int slack = 0, uses = 0;
        unsigned active = 0;
        for (int i = 0; i < size; ++i) if (index[i] == p) {
            ++uses;
            slack += chosen[i].degree - 27;
            for (int c = 0; c < 15; ++c)
                if (palette[c].marks[chosen[i].cut].singles >> a[c] & 1)
                    active |= 1u << c;
        }
        if (uses == 1) continue;
        int total = 0, at[10]{};
        unsigned rootInside = 0;
        for (int c = 0; c < 15; ++c) {
            const auto &m = palette[c];
            if (!(m.free & 1)) rootInside |= 1u << c;
            bool fan = active >> c & 1;
            bool complement = a[c] != external && m.pairs == 3;
            bool rootMark = a[c] == external && (m.free & 1);
            total += fan*m.pairs + complement + rootMark;
            for (int q = 0; q < n; ++q) if (q != p) {
                int b = chosen[id[q]].partner[c];
                at[q] += (fan && b == external) + (complement && b != external)
                         + (rootMark && b == 0);
            }
        }
        if (total > 28 + slack) return false;
        for (int q = 0; q < n; ++q) if (q != p) {
            if (at[q] > 7 + slack) return false;
            if (at[q] == 7 + slack) {
                allowed[p][q] &= rootInside;
                allowed[q][p] = allowed[p][q];
                if (!allowed[p][q]) return false;
            }
        }
    }

    // Real joining colours give a proper edge colouring with these quotas.
    Edge links[36];
    int length = 0;
    for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j)
        links[length++] = {i, j, allowed[i][j]};
    std::sort(links, links + length, [](Edge a, Edge b) {
        return popcount(a.allowed) < popcount(b.allowed);
    });
    unsigned used[9]{};
    auto colour = [&](auto &&self, int k) -> bool {
        if (k == length) return *std::max_element(need, need+15) <= 0;
        auto [i,j,mask] = links[k];
        for (unsigned r = mask & ~(used[i] | used[j]); r; r &= r-1) {
            int c = countr_zero(r);
            used[i] ^= 1u << c;
            used[j] ^= 1u << c;
            --need[c];
            if (self(self, k+1)) return true;
            ++need[c];
            used[i] ^= 1u << c;
            used[j] ^= 1u << c;
        }
        return false;
    };
    return colour(colour, 0);
}

// Branch on the cut with the shortest remaining list.
bool search(vector<List> &lists, int size) {
    ++counts.nodes;
    if (lists.empty()) return true;
    auto first = std::min_element(lists.begin(), lists.end(),
                                  [](const List &a, const List &b) { return a.size() < b.size(); });
    for (const auto &a : *first) {
        chosen[size] = a;
        if (!simultaneous(size+1)) continue;
        vector<List> next;
        for (auto it = lists.begin(); it != lists.end(); ++it) if (it != first) {
            auto &possible = next.emplace_back();
            for (const auto &b : *it)
                if (a.partner == b.partner || joining(a,b)) possible.push_back(b);
            if (possible.empty()) break;
        }
        if (next.size()+1 == lists.size() && (next.empty() || !next.back().empty())
            && search(next, size+1)) return true;
    }
    return false;
}

int bound[10];  // 24 + 2r - u, or -1 on an illegal cut

void test() {
    ++counts.patterns;
    vector<List> lists;
    for (int i = 0; i < 10; ++i) if (bound[i] >= 0) {
        if (bound[i] < 27) return;
        lists.push_back(choices(i));
        if (lists.back().empty()) return;
    }
    ++counts.individual;
    require(!search(lists, 0));
}

// Pair unused ordinary edges in increasing order of the first edge.
// All unpaired ordinary edges receive different single colours.
void doubles(int c, int start, unsigned unused) {
    if (c + popcount(unused) <= 15) {
        int k = c;
        for (unsigned r = unused; r; r &= r-1) setColour(k++, edges[countr_zero(r)]);
        while (k < 15) setColour(k++);
        test();
    }
    for (int i = start; i < 15; ++i) if (unused >> i & 1)
        for (int j = i+1; j < 15; ++j) if ((unused >> j & 1) && !(edges[i] & edges[j])) {
            unsigned pair = edges[i] | edges[j];
            bool keep = true;
            for (int k = 0; k < 10; ++k)
                if (bound[k] >= 0 && popcount(splits[k] & pair) != 2 && --bound[k] < 27)
                    keep = false;
            if (keep) {
                setColour(c, edges[i], edges[j]);
                doubles(c+1, i+1, unused ^ (1u << i) ^ (1u << j));
            }
            for (int k = 0; k < 10; ++k)
                if (bound[k] >= 0 && popcount(splits[k] & pair) != 2) ++bound[k];
        }
}

bool representative() {
    for (const auto &p : permutations) for (int i = 0; i < h; ++i) {
        unsigned e = chords[p[i+1]-1], image = 0;
        for (int j = 1; j <= 6; ++j) if (e >> p[j] & 1) image |= 1u << j;
        if (image < chords[i]) return false;
        if (image > chords[i]) break;
    }
    return true;
}

// A possible ordinary double is exceptional if every legal split making
// it unbalanced has at least three internal chords.
array<int, 3> exceptional{};
void score43(unsigned unused) {
    int count = 0;
    for (int i = 0; i < 15; ++i) if (unused >> i & 1)
        for (int j = i+1; j < 15; ++j) if ((unused >> j & 1) && !(edges[i] & edges[j])) {
            unsigned support = edges[i] | edges[j];
            bool found = false;
            for (int k = 0; k < 10; ++k)
                if (bound[k] >= 0 && bound[k] <= 28 && popcount(splits[k] & support) != 2)
                    found = true;
            if (!found) ++count;
        }
    require(count <= 2);
    ++exceptional[count];
}

void roots(int depth, unsigned unused) {
    if (depth < h) {
        for (unsigned r = unused; r; r &= r-1) {
            int i = countr_zero(r);
            if (edges[i] & (2u << depth)) continue;
            chords[depth] = edges[i];
            roots(depth+1, unused ^ (1u << i));
        }
        return;
    }
    ++counts.labelled;
    for (int i = 0; i < 10; ++i) {
        unsigned side = splits[i];
        bound[i] = 24;
        for (int j = 0; j < h; ++j) {
            unsigned bad = chords[j] | (2u << j);
            if (side == bad || (ordinary ^ side) == bad) {
                bound[i] = -1;
                break;
            }
            if (popcount(side & chords[j]) != 1) bound[i] += 2;
        }
    }
    if (h == 4) score43(unused);
    for (int b : bound) if (b >= 0 && b < 27) return;
    ++counts.retained;
    if (!representative()) return;
    ++counts.representatives;
    for (int i = 0; i < 6; ++i) setColour(i, 1 | (2u << i), i < h ? chords[i] : 0);
    doubles(6, 0, unused);
}
}  // namespace

int main() {
    constexpr Totals expected[]{
        {1, 0, 0, 0, 0, 0}, {10, 0, 0, 0, 0, 0}, {94, 0, 0, 0, 0, 0},
        {826, 0, 0, 0, 0, 0}, {6742, 0, 0, 0, 0, 0},
        {50740, 236, 5, 1009, 900, 1579835},
        {349060, 37180, 65, 4306, 2999, 311826}
    };
    int e = 0, s = 0;
    for (unsigned x = 2; x < 127; x += 2) {
        if (popcount(x) == 2) edges[e++] = x;
        if (popcount(x) == 3 && (x & 2)) splits[s++] = x;
    }
    require(e == 15 && s == 10);
    for (h = 0; h <= 6; ++h) {
        counts = {};
        permutations.clear();
        array<int,7> p{0,1,2,3,4,5,6};
        do {
            bool keep = true;
            for (int i = 1; i <= h; ++i) if (p[i] > h) keep = false;
            if (keep) permutations.push_back(p);
        } while (std::next_permutation(p.begin()+1, p.end()));
        roots(0, 32767);
        if (h == 4) require(exceptional == array{5944, 534, 264});
        require(counts == expected[h]);
        auto [labelled, retained, reps, patterns, individual, nodes] = counts;
        std::cout << h << ' ' << labelled << ' ' << retained << ' ' << reps << ' '
                  << patterns << ' ' << individual << ' ' << nodes << std::endl;
    }
}
