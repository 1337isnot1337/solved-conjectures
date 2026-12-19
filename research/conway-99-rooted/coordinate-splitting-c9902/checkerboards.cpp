// A necessary-condition check for seven rooted checkerboard directions.
// c++ -std=c++20 -O3 -march=native -Wall -Wextra checkerboards.cpp -o checkerboards
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

#ifdef NDEBUG
#error Keep assertions enabled
#endif

using namespace std;
using Mask = uint64_t;
using Row = __uint128_t;
using AxisMap = array<int, 7>;
using LabelMap = array<int, 84>;
constexpr int size_goal = 7;
constexpr Mask one(int i) { return Mask{1} << i; }
constexpr Row site(int i) { return Row{1} << i; }

int weight(Row r) {
    return popcount(Mask(r)) + popcount(Mask(r >> 64));
}

// The last bit is fixed to zero by negating all seven signs if needed.
int normalize(int v) { return v < 64 ? v : 127 - v; }

vector<int> elements(Mask s) {
    vector<int> v;
    for (; s; s &= s - 1) v.push_back(countr_zero(s));
    return v;
}

int permute(int v, const AxisMap& p) {
    int u = 0;
    for (int i = 0; i < 7; ++i) u |= ((v >> p[i]) & 1) << i;
    return u;
}

// Positive semidefiniteness by fraction-free Schur complements. Every
// input entry has magnitude <= 63. Minors up to order seven have absolute
// value at most 7! 63^7, so even intermediate products fit in 128 bits.
bool possible(Mask family) {
    auto v = elements(family);
    int n = v.size();
    for (int axis = 0; axis < 7; ++axis) {
        __int128 a[size_goal][size_goal];
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
            unsigned b = v[i] ^ v[j];
            int u = 7 - 2 * popcount(b);
            int w = ((b >> axis) & 1) ? -u : u;
            a[i][j] = 5 * ((u*u - 7)/2) - 7 * (w - 1);
        }
        __int128 last = 1;
        for (int i = 0; i < n; ++i) {
            if (a[i][i] < 0) return false;
            if (!a[i][i]) {
                for (int j = i+1; j < n; ++j) if (a[i][j]) return false;
                continue;
            }
            for (int j = i+1; j < n; ++j) for (int k = i+1; k < n; ++k) {
                auto t = a[i][i]*a[j][k] - a[i][k]*a[j][i];
                assert(t % last == 0);
                a[j][k] = t / last;
            }
            last = a[i][i];
        }
    }
    return true;
}

set<Mask> families() {
    vector<array<int, 64>> maps;
    AxisMap p {0,1,2,3,4,5,6};
    do {
        auto& t = maps.emplace_back();
        for (int v = 0; v < 64; ++v) t[v] = normalize(permute(v, p));
    } while (next_permutation(p.begin(), p.end()));
    set<Mask> level {1};
    for (int m = 2; m <= size_goal; ++m) {
        set<Mask> next;
        for (Mask family : level) for (int i = 1; i < 64; ++i) {
            if (family & one(i)) continue;
            Mask f = family | one(i);
            if (!possible(f)) continue;
            auto v = elements(f);
            Mask least = f;
            for (int b : v) for (const auto& map : maps) {
                Mask image = 0;
                for (int t : v) image |= one(map[t ^ b]);
                least = min(least, image);
            }
            next.insert(least);
        }
        level.swap(next);
        cout << m << " directions, " << level.size() << " families" << endl;
    }
    return level;
}

int first[84], second[84], index_of[14][14], overlap[84][84];
int value[84][64];

void labels() {
    int h = 0;
    for (int i = 0; i < 14; ++i) for (int j = i+1; j < 14; ++j) {
        if (i/2 == j/2) continue;
        first[h] = i;
        second[h] = j;
        index_of[i][j] = index_of[j][i] = h;
        for (int v = 0; v < 64; ++v)
            value[h][v] = 1 - 2*((i ^ j ^ (v >> (i/2)) ^ (v >> (j/2))) & 1);
        ++h;
    }
    assert(h == 84 && index_of[0][2] == 0);
    for (int i = 0; i < 84; ++i) for (int j = 0; j < 84; ++j)
        overlap[i][j] = (first[i] == first[j]) + (first[i] == second[j])
                      + (second[i] == first[j]) + (second[i] == second[j]);
}

// Relabel a chosen row as {0,2}. Minimize its family under the stabilizer
// to reuse row lists, recording how each exterior site is put back.
Mask to_first(Mask family, int id, LabelMap& back) {
    int a = first[id], b = second[id];
    Mask best = ~Mask{0};
    AxisMap p {a/2, b/2};
    int r = 2;
    for (int k = 0; k < 7; ++k) if (k != a/2 && k != b/2) p[r++] = k;
    auto v = elements(family);
    for (int swap_roots = 0; swap_roots < 2; ++swap_roots) {
        do {
            auto image = v;
            for (int& s : image) s = permute(s, p);
            for (int z = (a%2) + 2*(b%2); z < 128; z += 4) {
                Mask f = 0;
                for (int s : image) f |= one(normalize(s ^ z));
                if (f >= best) continue;
                best = f;
                auto parent = [&](int i) { return 2*p[i/2] + ((i ^ (z >> (i/2))) & 1); };
                for (int i = 0; i < 84; ++i)
                    back[i] = index_of[parent(first[i])][parent(second[i])];
            }
        } while (next_permutation(p.begin()+2, p.end()));
        swap(a, b);
        swap(p[0], p[1]);
    }
    assert(back[0] == id);
    return best;
}

using Option = array<unsigned char, 12>;
using Lists = map<Mask, vector<Option>>;

// Enumerate simple graphs on 14 anchors with degree one on the first
// two axes and two elsewhere. Each edge is an exterior neighbor. Test
// the signed sums in batches of 64 rows, one bit per option.
struct RowGenerator {
    vector<pair<Mask, vector<Option>*>> queries;
    Mask opposite[84]{}, selected[64]{};
    Option row{}, batch[64]{};
    int need[14];
    unsigned used = 0;
    uint64_t total = 0;

    explicit RowGenerator(Lists& options) {
        for (auto& [f, rows] : options) queries.emplace_back(f, &rows);
        for (int i = 0; i < 84; ++i) for (int t = 0; t < 64; ++t)
            if (value[i][t] != value[0][t]) opposite[i] |= one(t);
        for (int i = 0; i < 14; ++i) need[i] = (i < 4 ? 1 : 2);
    }

    void flush() {
        if (!used) return;
        for (auto& [f, options] : queries) {
            Mask ok = selected[countr_zero(f)];
            for (Mask t = f & (f-1); t && ok; t &= t - 1)
                ok &= selected[countr_zero(t)];
            for (; ok; ok &= ok-1) options->push_back(batch[countr_zero(ok)]);
        }
        used = 0;
        fill_n(selected, 64, 0);
    }

    void accept() {
        ++total;
        // A direction requires exactly eight opposite signs in this row.
        // Binary counters for all 64 directions simultaneously.
        Mask a = 0, b = 0, c = 0, d = 0;
        for (int i : row) {
            Mask t = opposite[i];
            d ^= c & b & a & t;
            c ^= b & a & t;
            b ^= a & t;
            a ^= t;
        }
        Mask ok = d & ~(a | b | c);
        for (; ok; ok &= ok-1) selected[countr_zero(ok)] |= one(used);
        batch[used++] = row;
        if (used == 64) flush();
    }

    void extend(int i, int start, int len) {
        while (i < 14 && !need[i]) { ++i; start = i+1; }
        if (i == 14) {
            assert(len == 12);
            accept();
            return;
        }
        for (int j = start; j < 14; ++j) {
            if (!need[j] || i/2 == j/2 || (i == 0 && j == 2)) continue;
            --need[i];
            --need[j];
            row[len] = index_of[i][j];
            extend(i, j+1, len+1);
            ++need[i];
            ++need[j];
        }
    }
};

// For any two distinct sites, the two rows must agree on their adjacency
// and have the prescribed number of common exterior neighbors.
using Domains = array<vector<Row>, 84>;

bool compatible(int i, int j, Row u, Row v) {
    int edge = (u >> j) & 1;
    return ((v >> i) & 1) == Row(edge)
        && weight(u & v) + edge + overlap[i][j] == 2;
}

bool prune(Domains& rows, vector<int>& live) {
    bool changed;
    do {
        sort(live.begin(), live.end(), [&](int i, int j) { return rows[i].size() < rows[j].size(); });
        changed = false;
        for (int j : live) for (int i : live) {
            if (i == j) continue;
            auto& dst = rows[i];
            auto& src = rows[j];
            changed |= erase_if(dst, [&](Row u) {
                return none_of(src.begin(), src.end(), [&](Row v) { return compatible(i, j, u, v); });
            }) != 0;
            if (dst.empty()) return false;
        }
    } while (changed);
    return true;
}

bool survives(int pivot, Row row, const Domains& choices) {
    Domains rows;
    vector<int> live;
    for (int phase : {1, 0}) {
        for (int i = 0; i < 84; ++i) {
            if (i == pivot || int((row >> i) & 1) != phase) continue;
            for (Row v : choices[i]) if (compatible(pivot, i, row, v)) rows[i].push_back(v);
            if (rows[i].empty()) return false;
            live.push_back(i);
        }
        if (!prune(rows, live)) return false;
    }
    return true;
}

int main() {
    labels();
    auto cases = families();
    Lists lists;
    for (Mask f : cases) for (int i = 0; i < 84; ++i) {
        LabelMap back{};
        lists.try_emplace(to_first(f, i, back));
    }
    RowGenerator gen(lists);
    gen.extend(0, 1, 0);
    gen.flush();
    cout << lists.size() << " row queries, " << gen.total << " raw rows" << endl;
    assert(gen.total == 56011010);

    int empty = 0;
    uint64_t trials = 0;
    for (Mask f : cases) {
        Domains choices;
        int pivot = 0;
        for (int i = 0; i < 84; ++i) {
            LabelMap back{};
            Mask query = to_first(f, i, back);
            for (const Option& v : lists.at(query)) {
                Row row = 0;
                for (int j : v) row |= site(back[j]);
                assert(weight(row) == 12 && !(row & site(i)));
                choices[i].push_back(row);
            }
            if (choices[i].size() < choices[pivot].size()) pivot = i;
        }
        if (choices[pivot].empty()) ++empty;
        for (Row row : choices[pivot]) {
            ++trials;
            if (survives(pivot, row, choices)) {
                cerr << "Surviving family " << f << ", pivot " << pivot << endl;
                return 1;
            }
        }
    }
    cout << empty << " empty domains, " << trials << " pivot trials, 0 survivors" << endl;
}
