// Score 45 for a prescribed root. Compile as C++17, see exchanges.md.
// As in Boruszewski's rainbow-roots search, an exterior vertex gives
// a star. A pair of stars also constrains the edge between their centres.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

#ifdef NDEBUG
#error "This checker requires assertions."
#endif

using Star = std::array<int, 6>;
using Graph = std::array<std::array<int, 8>, 8>;
using Row = std::array<int, 4>;
using Mask = unsigned;
using Stars = std::vector<Star>;
using List = std::vector<int>;

constexpr Mask bit(int i) { return 1u << i; }
int size(Mask s) {
    int n = 0;
    while (s) {
        s &= s - 1;
        ++n;
    }
    return n;
}

void add(Graph& g, int i, int j, int c) { g[i][j] = g[j][i] = c; }

// Vertices 0 through 5 form the core, with root 0. The two doubled
// colours come first, the eleven single colours next, then two absent.
Graph core(const Row& row) {
    Graph g{};
    int single = 2;
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < i; ++j) {
            int e = bit(i) | bit(j);
            auto it = std::find(row.begin(), row.end(), e);
            int c = it == row.end() ? single++ : (it - row.begin()) / 2;
            add(g, i, j, c);
        }
    }
    assert(single == 13);
    return g;
}

// A seven-set can avoid the target either by having a tripled colour
// or by having no legal cut with h + 3j ≤ 9.
bool avoids(const Graph& g, int omitted) {
    std::array<Mask, 15> ends{};
    for (int i = 0; i < 8; ++i) {
        if (i == omitted) continue;
        for (int j = 0; j < i; ++j) {
            if (j != omitted) ends[g[i][j]] |= bit(i) | bit(j);
        }
    }
    int h = 0, d = 0;
    std::array<Mask, 6> rooted{};
    std::array<Mask, 7> ordinary{};
    for (Mask e : ends) {
        if (size(e) == 6) return true;
        if (size(e) != 4) continue;
        if (e & 1) rooted[h++] = e ^ 1;
        else ordinary[d++] = e;
    }
    Mask six = 254u ^ bit(omitted);
    for (Mask a = six; a; a = (a - 1) & six) {
        Mask b = six ^ a;
        if (a > b || size(a) != 3) continue;
        bool legal = true;
        for (int k = 0; k < h; ++k)
            if (rooted[k] == a || rooted[k] == b) legal = false;
        if (!legal) continue;
        int score = h;
        for (int k = 0; k < d; ++k)
            if (size(a & ordinary[k]) == 2) score += 3;
        if (score <= 9) return false;
    }
    return true;
}

void enumerate(Graph& g, Stars& stars, int i = 0, Mask used = 0) {
    if (i == 6) {
        if (avoids(g, 7)) {
            Star s;
            std::copy_n(g[6].begin(), 6, s.begin());
            stars.push_back(s);
        }
        return;
    }
    for (int c = 2; c < 15; ++c) {
        if (used & bit(c)) continue;
        bool free = true;
        for (int j = 0; j < 6; ++j)
            if (i != j && g[i][j] == c) free = false;
        if (!free) continue;
        add(g, i, 6, c);
        enumerate(g, stars, i + 1, used | bit(c));
    }
}

Mask options(Graph g, const Star& a, const Star& b) {
    Mask used = 0, allowed = 0;
    for (int i = 0; i < 6; ++i) {
        if (a[i] == b[i]) return 0;
        add(g, i, 6, a[i]);
        add(g, i, 7, b[i]);
        used |= bit(a[i]) | bit(b[i]);
    }
    for (int c = 0; c < 15; ++c) {
        if (used & bit(c)) continue;
        add(g, 6, 7, c);
        int i = 1;
        while (i <= 5 && avoids(g, i)) ++i;
        if (i == 6) allowed |= bit(c);
    }
    return allowed;
}

int uses(const Star& s, int c) {
    return std::find(s.begin(), s.end(), c) != s.end();
}

struct Search {
    Graph g;
    Stars stars;
    std::vector<std::vector<int>> cache;

    int blanks(int u) const { return uses(stars[u], 13) + uses(stars[u], 14); }

    Mask join(int u, int v) {
        if (v > u) std::swap(u, v);
        int& entry = cache[u][v];
        if (entry < 0) entry = options(g, stars[u], stars[v]);
        return entry;
    }

    // A star cannot be the endpoint of two edges forced to one colour.
    bool consistent(const List& selected) {
        for (int u : selected) {
            Mask forced = 0;
            for (int v : selected) {
                if (u == v) continue;
                Mask colours = join(u, v);
                if (size(colours) == 1) {
                    if (forced & colours) return false;
                    forced |= colours;
                }
            }
        }
        return true;
    }

    // Put the three exterior centres at 4,5,6. Retain the root and
    // each of the ten triples of ordinary core vertices in turn.
    bool allAvoid(Graph& r, int u, int v, int w) const {
        for (int i = 1; i < 6; ++i) {
            for (int j = 1; j < i; ++j) {
                for (int k = 1; k < j; ++k) {
                    const int old[] = {0, i, j, k};
                    for (int x = 0; x < 4; ++x) {
                        for (int y = 0; y < x; ++y) add(r, x, y, g[old[x]][old[y]]);
                        add(r, x, 4, stars[u][old[x]]);
                        add(r, x, 5, stars[v][old[x]]);
                        add(r, x, 6, stars[w][old[x]]);
                    }
                    if (!avoids(r, 7)) return false;
                }
            }
        }
        return true;
    }

    // Different triangles may choose their joining colours independently.
    bool triangle(int u, int v, int w) {
        Graph r{};
        Mask uv = join(u, v), uw = join(u, w), vw = join(v, w);
        for (int a = 0; a < 15; ++a) {
            if (!(uv & bit(a))) continue;
            add(r, 4, 5, a);
            for (int b = 0; b < 15; ++b) {
                if (a == b || !(uw & bit(b))) continue;
                add(r, 4, 6, b);
                for (int c = 0; c < 15; ++c) {
                    if (c == a || c == b || !(vw & bit(c))) continue;
                    add(r, 5, 6, c);
                    if (allAvoid(r, u, v, w)) return true;
                }
            }
        }
        return false;
    }

    bool triangles(const List& s) {
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < i; ++j)
                for (int k = 0; k < j; ++k)
                    if (!triangle(s[i], s[j], s[k])) return false;
        return true;
    }

    // Only four stars omit each absent colour. Six stars need two uses,
    // five need one. In the latter search also test all ten triangles.
    bool possible(List& selected, const List& candidates, int needA, int needB, int goal) {
        int left = goal - int(selected.size());
        if (std::max(needA, needB) > left) return false;
        if (!left) return goal == 6 || triangles(selected);
        for (int i = 0; i + left <= int(candidates.size()); ++i) {
            int u = candidates[i];
            if (needA + needB > left * blanks(u)) break;
            selected.push_back(u);
            if (consistent(selected)) {
                List next;
                if (left > 1) {
                    for (int j = i + 1; j < int(candidates.size()); ++j)
                        if (join(u, candidates[j])) next.push_back(candidates[j]);
                }
                if (possible(selected, next, std::max(0, needA - uses(stars[u], 13)),
                              std::max(0, needB - uses(stars[u], 14)), goal)) return true;
            }
            selected.pop_back();
        }
        return false;
    }

    // Optional binary input to the Lean replay. Work in enumeration order,
    // before sorting. An unqueried pair gets every colour, so skipped
    // table entries can never produce a false exclusion.
    void writeTables() const {
        auto word = [](int v) {
            std::cout.put(v & 255);
            std::cout.put(v >> 8);
        };
        word(int(stars.size()));
        for (const auto& s : stars)
            std::cout.put(uses(s, 13) + 2 * uses(s, 14));
        for (const auto& r : cache)
            for (int m : r) word(m < 0 ? 32767 : m);
    }

    void check(const Row& row, int expected, bool tables) {
        g = core(row);
        enumerate(g, stars);
        int n = int(stars.size());
        assert(n == expected);
        List order(n), selected;
        std::iota(order.begin(), order.end(), 0);
        std::stable_sort(order.begin(), order.end(),
                         [&](int u, int v) { return blanks(u) > blanks(v); });
        for (int i = 0; i < n; ++i) cache.emplace_back(i, -1);
        assert(!possible(selected, order, 2, 2, 6));
        if (tables) writeTables();
        else {
            assert(!possible(selected, order, 1, 1, 5));
            std::cout << n << " stars, no compatible six, no five passing the triangle tests\n";
        }
    }
};

int main(int argc, char* argv[]) {
    bool tables = argc == 2 && std::string(argv[1]) == "--tables";
    if (argc != 1 && !tables) return 2;
    // Same order and old edge masks as WildExtensions.rows.
    const Row rows[] = {
        {3,12,5,10}, {3,12,5,18}, {3,12,5,24}, {3,12,5,48},
        {3,12,6,24}, {3,12,6,48}, {3,12,17,36}, {3,12,18,36},
        {3,12,20,40}, {6,24,10,20}, {6,24,10,36}
    };
    const int counts[] = {2098, 3113, 3429, 2826, 4460, 2462, 3854, 2751, 1850, 820, 4452};
    for (int i = 0; i < 11; ++i) Search{}.check(rows[i], counts[i], tables);
    return std::cout.flush() ? 0 : 1;
}
