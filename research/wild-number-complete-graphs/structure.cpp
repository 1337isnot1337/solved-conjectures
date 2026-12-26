// Five valid exterior vertices at score 44. See structure.md.
// Reuse the single-star, pair-list and matching bounds at the same score.
#define WILD_EXCHANGES44_NO_MAIN
#include "exchanges44.cpp"

namespace {
constexpr Row rows[] = {
    {3,12,5,10}, {3,12,5,18}, {3,12,5,24}, {3,12,5,48},
    {3,12,6,24}, {3,12,6,48}, {3,12,17,36}, {3,12,18,36},
    {3,12,20,40}, {6,24,10,20}, {6,24,10,36}
};

using CountsRow = std::array<long long, 5>;
// Group, retained stars, pairs, selections and calls to triangle.
constexpr CountsRow expected[] = {
    {8, 5268, 3353456, 26753, 92772},
    {4, 6896, 5687741, 188129, 466830},
    {2, 7718, 7468463, 1199163, 2954650},
    {4, 6458, 5077415, 232344, 694244},
    {2, 11016, 12842551, 10508057, 64289980},
    {4, 6904, 5467168, 743010, 4131618},
    {4, 8362, 8617170, 1224305, 3104747},
    {2, 7717, 6885172, 3424361, 19366594},
    {4, 5614, 3554631, 46528, 195520},
    {16, 3204, 894912, 31, 139},
    {4, 14567, 19870047, 18307882, 144098758},
};

struct Five : Search {
    int old[6][6]{};
    struct Relabel { int v[6], c[15]; };
    std::vector<Relabel> group;
    int paint[5][5]{};
    struct Edge { int i, j; Mask list; };
    Edge edges[10]{};
    Mask used[5]{};
    long long leaves = 0, triangles = 0;

    explicit Five(Row r) : Search(r) {
        for (int i = 0; i < 6; ++i)
            for (int j = 0; j < i; ++j) {
                Mask e = bit(i) | bit(j);
                auto it = std::find(r.begin(), r.end(), e);
                int c = it == r.end() ? int(std::find(core.begin(), core.end(), e) - core.begin())
                                      : int(it - r.begin()) / 2;
                assert(c < 13);
                old[i][j] = old[j][i] = c;
            }
        // Step through the permutations fixing the root. Each must induce
        // a bijection of old colours. Absent colours may be exchanged.
        Relabel g{{0, 1, 2, 3, 4, 5}, {}};
        do {
            std::fill(g.c, g.c+13, -1);
            bool ok = true;
            Mask seen = 0;
            for (int i = 0; i < 6; ++i)
                for (int j = 0; j < i; ++j) {
                    int a = old[i][j], b = old[g.v[i]][g.v[j]];
                    if (g.c[a] >= 0 && g.c[a] != b) ok = false;
                    g.c[a] = b;
                    seen |= bit(b);
                }
            if (ok && seen == bit(13)-1) {
                g.c[13] = 13;
                g.c[14] = 14;
                group.push_back(g);
                std::swap(g.c[13], g.c[14]);
                group.push_back(g);
            }
        } while (std::next_permutation(g.v+1, g.v+6));
    }

    // Replacing an old ordinary vertex cannot create a core with 14
    // distinct colours in the case considered here.
    bool allowed(const Star& s) const {
        for (int t = 1; t <= 5; ++t) {
            Mask seen = 0;
            for (int i = 0; i < 6; ++i)
                for (int j = 0; j < i; ++j) {
                    int c = i == t ? s.colour[j] : j == t ? s.colour[i] : old[i][j];
                    seen |= bit(c);
                }
            if (count(seen) >= 14) return false;
        }
        return true;
    }

    // Among equivalent choices of five, keep one with earliest first star.
    bool firstInOrbit(const Star& s) const {
        for (const auto& g : group) {
            std::array<int, 6> image{};
            for (int i = 0; i < 6; ++i) image[g.v[i]] = g.c[s.colour[i]];
            int p = g.c[13] == 13 ? s.priority :
                    2 * (s.priority & 1) + (s.priority >> 1);
            if (p > s.priority || (p == s.priority && image < s.colour)) return false;
        }
        return true;
    }

    // Test the ten choices of three old ordinary vertices. Use positions
    // 0,2,3,4 for the four retained core vertices and 5,6,7 for the stars.
    bool triangle(int i, int j, int k) {
        ++triangles;
        for (int a = 1; a < 6; ++a)
            for (int b = 1; b < a; ++b)
                for (int c = 1; c < b; ++c) {
                    Ends ends{};
                    int v[] = {0, a, b, c};
                    Mask x[] = {1, 4, 8, 16};
                    for (int p = 0; p < 4; ++p) {
                        for (int q = 0; q < p; ++q)
                            ends[old[v[p]][v[q]]] |= x[p] | x[q];
                        ends[stars[chosen[i]].colour[v[p]]] |= x[p] | 32;
                        ends[stars[chosen[j]].colour[v[p]]] |= x[p] | 64;
                        ends[stars[chosen[k]].colour[v[p]]] |= x[p] | 128;
                    }
                    ends[paint[i][j]] |= 96;
                    ends[paint[i][k]] |= 160;
                    ends[paint[j][k]] |= 192;
                    Cost total;
                    for (Mask m : ends) total.add(cost[1][m]);
                    bool high = total.avoids({});
                    if (triangles % 4093 == 0) assert(high == avoids(ends, 1));
                    if (!high) return false;
                }
        return true;
    }

    // Counts of colours used at least one, two and three times. For a
    // remaining list, count every possible colour to get upper bounds.
    struct Counts {
        Mask one = bit(13) - 1, two = 3, three = 0;
        void add(Mask m) {
            three |= two & m;
            two |= one & m;
            one |= m;
        }
    };

    // Use a single proper assignment for all ten joining edges. Check
    // each triangle as soon as its third edge receives a colour.
    bool colour(int n, Counts now) {
        if (!n) return now.three == all;
        Counts upper = now;
        int best = -1, least = 16;
        Mask choices = 0;
        for (int e = 0; e < n; ++e) {
            auto [i, j, list] = edges[e];
            Mask m = list & ~(used[i] | used[j]);
            if (!m) return false;
            upper.add(m);
            if (count(m) < least) {
                least = count(m);
                best = e;
                choices = m;
            }
        }
        if (upper.three != all) return false;
        std::swap(edges[best], edges[n-1]);
        auto [i, j, list] = edges[n-1];
        for (Mask left = choices; left; left &= left-1) {
            Mask m = left & -left;
            paint[i][j] = paint[j][i] = first(m);
            used[i] |= m;
            used[j] |= m;
            bool ok = true;
            for (int k = 0; k < 5 && ok; ++k)
                if (k != i && k != j && paint[i][k] >= 0 && paint[j][k] >= 0)
                    ok = triangle(i, j, k);
            Counts next = now;
            next.add(m);
            if (ok && colour(n-1, next)) return true;
            used[i] ^= m;
            used[j] ^= m;
            paint[i][j] = paint[j][i] = -1;
        }
        std::swap(edges[best], edges[n-1]);
        return false;
    }

    bool leaf() {
        ++leaves;
        Counts now;
        int n = 0;
        for (int i = 0; i < 5; ++i) {
            now.add(stars[chosen[i]].used);
            for (int j = 0; j < i; ++j) {
                edges[n++] = {i, j, join[chosen[i]][chosen[j]]};
                paint[i][j] = paint[j][i] = -1;
            }
        }
        return colour(n, now);
    }

    bool select(int k, int missing, int start) {
        int words = int(candidates[k].size());
        for (int w = start; w < words; ++w) {
            for (Word left = candidates[k][w]; left; left &= left-1) {
                int u = 64*w + first(left);
                int p = stars[u].priority;
                if (!k && !firstInOrbit(stars[u])) continue;
                if (((missing & 2) && p < 2) || (missing && !p)) return false;
                int next = missing & ~p;
                if (k == 4 && next) continue;
                chosen[k] = u;
                if (!consistent(k+1)) continue;
                if (k == 4) {
                    if (leaf()) return true;
                    continue;
                }
                for (int j = w; j < words; ++j)
                    candidates[k+1][j] = candidates[k][j] & later[u][j];
                if (select(k+1, next, w)) return true;
            }
        }
        return false;
    }

    void check(int id) {
        enumerate({}, core);
        stars.erase(std::remove_if(stars.begin(), stars.end(),
            [&](const Star& s) { return !allowed(s); }), stars.end());
        std::stable_sort(stars.begin(), stars.end(), [](const Star& a, const Star& b) {
            return a.priority > b.priority ||
                   (a.priority == b.priority && a.colour < b.colour);
        });
        int n = int(stars.size()), words = (n+63)/64, pairs = 0;
        later.assign(n, Bits(words));
        for (auto& v : candidates) v.resize(words);
        for (int i = 0; i < n; ++i) {
            join.emplace_back(i);
            candidates[0][i/64] |= Word(1) << (i%64);
            for (int j = 0; j < i; ++j) {
                Mask m = options(stars[i], stars[j], false);
                if ((i*n+j) % 4093 == 0) assert(m == options(stars[i], stars[j], true));
                if (m) {
                    ++pairs;
                    join[i][j] = m;
                    later[j][i/64] |= Word(1) << (i%64);
                }
            }
        }
        assert(!select(0, 3, 0));
        CountsRow row{int(group.size()), n, pairs, leaves, triangles};
        assert(row == expected[id-1]);
        std::cout << id << " " << group.size() << " " << n << " " << pairs << " " << leaves
                  << " " << triangles << std::endl;
    }
};
} // namespace

int main() {
    initCosts();
    for (int id = 1; id <= 11; ++id)
        Five(rows[id-1]).check(id);
}
