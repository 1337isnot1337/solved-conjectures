// Score 43 with a prescribed root. See exchanges43.md.
// The star and pair tests adapt exchanges44.cpp. New tests use smaller
// cores after replacement and simultaneous choices on triangles.
#include <bit>
#include <map>
#include <string>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "This checker requires assertions."
#endif

using Mask = unsigned;
using Word = std::uint64_t;
using Ends = std::array<std::uint8_t, 15>;  // vertex mask for each colour
using Row = std::array<Mask, 4>;
using Bits = std::vector<Word>;

constexpr Mask bit(int i) { return 1u << i; }
constexpr Mask all = bit(15) - 1;
int count(Word m) { return std::popcount(m); }
int first(Word m) { return std::countr_zero(m); }

struct Star {
    std::array<int, 6> colour{};
    Mask used = 0;
    std::array<int, 6> key{};
    int degree = 0, blanks = 0;
    Mask on[10]{};   // colours on each choice of four old vertices
    int to[15]{};    // old endpoint by colour
};

// A direct score test, also used to check the faster pair test.
bool avoids(const Ends& ends, int omit) {
    for (Mask m : ends) if (count(m) == 6) return true;
    Mask six = 254 ^ bit(omit);
    for (Mask a = six; a; a = (a - 1) & six) {
        Mask b = six ^ a;
        if (a > b || count(a) != 3) continue;
        int score = 0;
        bool legal = true;
        for (Mask m : ends) {
            if (count(m) != 4) continue;
            if (m & 1) {
                if ((m ^ 1) == a || (m ^ 1) == b) legal = false;
                ++score;
            } else if (count(m & a) == 2) score += 3;
        }
        if (legal && score <= 7) return false;
    }
    return true;
}

// Each of the ten six-bit fields holds h + 3j for one split. It is at
// most 30, so adding 24 cannot carry. Bit 5 then detects a score >= 8.
constexpr Word ones = ((Word(1) << 60) - 1) / 63;
constexpr Word flags = 32 * ones;
struct Cost {
    Word score = 0, blocked = 0;
    void add(const Cost& c) { score += c.score; blocked |= c.blocked; }
    bool avoids(const Cost& c) const {
        return (((score + c.score + 24 * ones) | blocked | c.blocked) & flags) == flags;
    }
} cost[6][256];

void initCosts() {
    for (int omit = 1; omit <= 5; ++omit) {
        Mask six = 254 ^ bit(omit);
        for (Mask m = 0; m < 256; ++m) {
            Cost& c = cost[omit][m];
            if (count(m) == 6) c.blocked = flags;
            if (count(m) != 4) continue;
            int k = 0;
            for (Mask a = six; a; a = (a - 1) & six) {
                Mask b = six ^ a;
                if (a > b || count(a) != 3) continue;
                Word unit = Word(1) << (6 * k++);
                if (m & 1) {
                    c.score += unit;
                    if ((m ^ 1) == a || (m ^ 1) == b) c.blocked |= 32 * unit;
                } else if (count(m & a) == 2) c.score += 3 * unit;
            }
            assert(k == 10);
        }
    }
}

// Rows 1 through 11 as in WildExtensions. Rows 12 and 13 have a single
// double, meeting or missing the root respectively. Row 14 is rainbow.
constexpr Row rows[] = {
    {3,12,5,10}, {3,12,5,18}, {3,12,5,24}, {3,12,5,48},
    {3,12,6,24}, {3,12,6,48}, {3,12,17,36}, {3,12,18,36},
    {3,12,20,40}, {6,24,10,20}, {6,24,10,36},
    {3,12,0,0}, {6,24,0,0}, {0,0,0,0}
};
using Graph = std::array<std::array<int, 7>, 7>;
int matching[64][64];
int pattern[46][46];

int rowIndex(const Row& r) {
    return pattern[matching[r[0]][r[1]]][matching[r[2]][r[3]]];
}

void initPatterns() {
    int k = 0;
    for (int i = 0; i < 64; ++i) if (count(i) == 2)
        for (int j = i + 1; j < 64; ++j) if (count(j) == 2 && !(i & j))
            matching[i][j] = matching[j][i] = ++k;
    assert(k == 45);
    int cases = 0;
    for (int id = 1; id <= 14; ++id) {
        int p[] = {1,2,4,8,16,32};
        do {
            Row r{};
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 6; ++j)
                    if (rows[id-1][i] & bit(j)) r[i] |= p[j];
            int a = matching[r[0]][r[1]], b = matching[r[2]][r[3]];
            if (!pattern[a][b]) ++cases;
            else assert(pattern[a][b] == id);
            pattern[a][b] = pattern[b][a] = id;
        } while (std::next_permutation(p + 1, p + 6));
    }
    assert(cases == 765 + 45 + 1);
}

// Returns 0 if this six-set has a triple or more than two doubles.
int classify(const Graph& g) {
    Row r{};
    Mask seen[15]{};
    int n = 0;
    for (int i = 1; i < 6; ++i) for (int j = 0; j < i; ++j) {
        int c = g[i][j];
        Mask e = bit(i) | bit(j);
        if (seen[c]) {
            if (seen[c] == 64 || n == 4) return 0;
            r[n++] = seen[c];
            r[n++] = e;
            seen[c] = 64;
        } else seen[c] = e;
    }
    int id = rowIndex(r);
    assert(id);
    return id;
}

// Retain four core vertices including 0. Local bits 0..3 are used for
// the replacement test, and 0,2,3,4 for the score table omitting bit 1.
struct Four {
    int v[4]{};
    Mask local[6]{}, present = 0, twice = 0;
    int single[15]{}, paired[15]{};
    Ends start{};
    static constexpr Mask q[] = {1,4,8,16};

    void init(const Graph& g, int i, int j) {
        int n = 0;
        for (int a = 0; a < 6; ++a) if (a != i && a != j) {
            v[n] = a;
            local[a] = bit(n);
            for (int l = 0; l < n; ++l) {
                int c = g[a][v[l]];
                start[c] |= q[l] | q[n];
                Mask edge = bit(l) | bit(n);
                if (present & bit(c)) {
                    twice |= bit(c);
                    paired[c] = matching[single[c]][edge];
                } else single[c] = edge;
                present |= bit(c);
            }
            ++n;
        }
        assert(n == 4);
    }

    int index(int c, const Star& a, const Star& b, Mask x, Mask y) const {
        if (twice & bit(c)) return paired[c];
        int f = single[c], g = 0;
        if (x & bit(c)) g = 16 | local[a.to[c]];
        if (y & bit(c)) {
            if (!f) f = g;
            g = 32 | local[b.to[c]];
        }
        assert(matching[f][g]);
        return matching[f][g];
    }

    // The joining colour cannot occur on either star. With two existing
    // doubles an extra double leaves this test. With one existing double
    // an extra double is essential. Called only after excluding rows 12-14.
    Mask filter(Mask allowed, const Star& a, const Star& b, int t, Mask prior) const {
        Mask x = a.on[t], y = b.on[t];
        Mask rep = twice | (present & (x | y)) | (x & y);
        if (count(rep) > 2 || (present & x & y) || (twice & (x | y))) return allowed;
        if (!rep) return 0;
        int f = index(first(rep), a, b, x, y);
        rep &= rep - 1;
        if (rep) {
            int g = index(first(rep), a, b, x, y);
            return prior & bit(pattern[f][g]) ? (allowed & present) : allowed;
        }
        allowed &= present;
        for (Mask left = allowed & ~twice; left; left &= left - 1) {
            int c = first(left), g = matching[single[c]][48];
            if (prior & bit(pattern[f][g])) allowed ^= bit(c);
        }
        return allowed;
    }
};

struct Search {
    Graph g{};
    Four cuts[10];
    int doubles;
    Ends core{}, base[6]{};
    std::vector<Star> stars;
    std::vector<std::vector<std::uint16_t>> join;
    std::vector<Bits> later;
    Bits candidates[11];
    int chosen[10]{};

    // Doubled colours first, then single colours and finally absent ones.
    explicit Search(const Row& row) {
        doubles = (row[0] != 0) + (row[2] != 0);
        int single = doubles;
        for (int i = 0; i < 6; ++i) {
            for (int j = 0; j < i; ++j) {
                Mask e = bit(i) | bit(j);
                auto it = std::find(row.begin(), row.end(), e);
                int c = it == row.end() ? single++ : int(it - row.begin()) / 2;
                g[i][j] = g[j][i] = c;
                assert(!(core[c] & e));
                core[c] |= e;
                for (int t = 1; t <= 5; ++t)
                    if (!(e & bit(t))) base[t][c] |= e;
            }
        }
        assert(single == 15 - doubles);
        int h = 0;
        for (int i = 1; i < 6; ++i) for (int j = 1; j < i; ++j) cuts[h++].init(g, i, j);
    }

    void enumerate(Star s, Ends ends, int i = 0) {
        if (i == 6) {
            if (avoids(ends, 7)) {
                s.blanks = 2 * (doubles == 2 && (s.used & bit(13)))
                           + (doubles >= 1 && (s.used & bit(14)));
                stars.push_back(s);
            }
            return;
        }
        for (int c = doubles; c < 15; ++c) {
            if ((s.used & bit(c)) || (core[c] & bit(i))) continue;
            s.colour[i] = c;
            s.used |= bit(c);
            ends[c] |= bit(i) | bit(6);
            enumerate(s, ends, i + 1);
            ends[c] = core[c];
            s.used ^= bit(c);
        }
    }

    // For each omitted ordinary vertex, compute the costs without the
    // joining edge once. Its colour is absent from both stars. Adding
    // it can leave a single, make a double, or disqualify the seven-set.
    Mask options(const Star& a, const Star& b, bool direct) const {
        for (int i = 0; i < 6; ++i) if (a.colour[i] == b.colour[i]) return 0;
        Mask allowed = all ^ (a.used | b.used);
        for (int t = 1; t <= 5 && allowed; ++t) {
            Ends ends = base[t];
            for (int i = 0; i < 6; ++i) if (i != t) {
                ends[a.colour[i]] |= bit(i) | bit(6);
                ends[b.colour[i]] |= bit(i) | bit(7);
            }
            Cost partial;
            if (!direct) {
                for (Mask m : ends) partial.add(cost[t][m]);
                if (partial.avoids({})) continue;
            }
            for (Mask left = allowed; left; left &= left - 1) {
                int c = first(left);
                Mask extended = ends[c] | bit(6) | bit(7);
                if (direct) {
                    Ends full = ends;
                    full[c] = extended;
                    if (!avoids(full, t)) allowed ^= bit(c);
                } else if (!partial.avoids(cost[t][extended])) allowed ^= bit(c);
            }
        }
        return allowed;
    }

    bool allowed(const Star& s, Mask prior) const {
        for (int x = 1; x < 6; ++x) {
            Graph h = g;
            for (int i = 0; i < 6; ++i) if (i != x) h[i][x] = h[x][i] = s.colour[i];
            if (prior & bit(classify(h))) return false;
        }
        return true;
    }

    // Slow independent check on sampled pairs after replacing two vertices.
    Mask direct(const Star& a, const Star& b, Mask prior) const {
        Mask m = options(a, b, true);
        for (const Four& cut : cuts) {
            Graph h{};
            for (int i = 0; i < 4; ++i) {
                for (int j = 0; j < i; ++j) h[i][j] = g[cut.v[i]][cut.v[j]];
                h[4][i] = a.colour[cut.v[i]];
                h[5][i] = b.colour[cut.v[i]];
            }
            for (Mask l = m; l; l &= l - 1) {
                h[5][4] = first(l);
                if (prior & bit(classify(h))) m ^= bit(h[5][4]);
            }
        }
        return m;
    }

    // All core automorphisms fixing 0, including both labellings of any
    // two absent colours. Store the least star in each orbit.
    void normalize() {
        std::array<int, 6> p = {0,1,2,3,4,5};
        for (Star& s : stars) s.key = s.colour;
        do {
            std::array<int, 15> map;
            map.fill(-1);
            bool ok = true;
            for (int i = 1; i < 6; ++i) for (int j = 0; j < i; ++j) {
                int& c = map[g[i][j]];
                int d = g[p[i]][p[j]];
                if (c >= 0 && c != d) ok = false;
                c = d;
            }
            if (!ok) continue;
            for (int t = 15 - doubles; t < 15; ++t) map[t] = t;
            for (int swap = 0; swap <= (doubles == 2); ++swap) {
                if (swap) std::swap(map[13], map[14]);
                for (Star& s : stars) {
                    std::array<int, 6> z{};
                    for (int i = 0; i < 6; ++i) z[p[i]] = map[s.colour[i]];
                    s.key = std::min(z, s.key);
                }
            }
        } while (std::next_permutation(p.begin() + 1, p.end()));
        // A low degree among stars using absent colours reduces branching.
        for (int i = 0; i < int(stars.size()); ++i) if (stars[i].blanks)
            for (int j = 0; j < i; ++j)
                if (stars[j].blanks && options(stars[i], stars[j], false)) {
                    ++stars[i].degree;
                    ++stars[j].degree;
                }
        std::sort(stars.begin(), stars.end(), [](const Star& a, const Star& b) {
            if (count(a.blanks) != count(b.blanks)) return count(a.blanks) > count(b.blanks);
            if (a.degree != b.degree) return a.degree < b.degree;
            if (a.key != b.key) return a.key < b.key;
            return a.colour < b.colour;
        });
    }

    // A triangle uses four old vertices (local bits 0,2,3,4) plus the
    // three centres (bits 5,6,7). OR the three contributions by colour.
    // The first contribution includes the edges of the four-set.
    using Packed = std::array<std::uint8_t, 16>;
    struct Projection { Packed part[3][10]{}; };
    std::vector<Projection> projected;

    void prepare() {
        projected.resize(stars.size());
        for (int i = 0; i < int(stars.size()); ++i) for (int h = 0; h < 10; ++h) {
            const Four& cut = cuts[h];
            auto& a = projected[i].part;
            std::copy_n(cut.start.begin(), 15, a[0][h].begin());
            for (int j = 0; j < 4; ++j) for (int t = 0; t < 3; ++t)
                a[t][h][stars[i].colour[cut.v[j]]] |= Four::q[j] | bit(t + 5);
        }
    }

    // Test the ten four-sets, preparing their partial costs lazily.
    // Keep all supported colours for a short product of lists. For a
    // longer product one witness suffices and we leave the lists unchanged.
    bool triangle(int i, int j, int k, Mask& a, Mask& b, Mask& c) const {
        if (count(a | b | c) < 3) return false;
        Mask needed = all ^ ((bit(15 - doubles) - 1) | stars[i].used | stars[j].used | stars[k].used);
        if (needed & ~(a | b | c)) return false;
        const auto& left = projected[i].part[0];
        const auto& mid = projected[j].part[1];
        const auto& right = projected[k].part[2];
        struct Test { Cost partial; Packed ends; };
        Test tests[10];
        int size = 0, built = 0;
        auto avoidsAll = [&](int x, int y, int z) {
            for (int t = 0; ; ++t) {
                while (t == size) {
                    if (built == 10) return true;
                    int h = built++;
                    auto& e = tests[size].ends;
                    for (int r = 0; r < 16; ++r) e[r] = left[h][r] | mid[h][r] | right[h][r];
                    Cost s{};
                    for (int r = 0; r < 15; ++r) s.add(cost[1][e[r]]);
                    if (!s.avoids({})) tests[size++].partial = s;
                }
                const auto& e = tests[t].ends;
                Cost s = tests[t].partial;
                s.add(cost[1][e[x] | 96]);
                s.add(cost[1][e[y] | 160]);
                if (!s.avoids(cost[1][e[z] | 192])) return false;
            }
        };
        Mask u = 0, v = 0, w = 0;
        bool collect = count(a) * count(b) * count(c) <= 20;
        for (Mask x = a; x; x &= x - 1) {
            Mask cx = x & -x;
            for (Mask y = b & ~cx; y; y &= y - 1) {
                Mask cy = y & -y;
                Mask last = c & ~(cx | cy);
                Mask miss = needed & ~(cx | cy);
                if (count(miss) > 1) continue;
                if (miss) last &= miss;
                for (Mask z = last; z; z &= z - 1) {
                    Mask cz = z & -z;
                    if ((u & cx) && (v & cy) && (w & cz)) continue;
                    if (!avoidsAll(first(x), first(y), first(z))) continue;
                    if (!collect) return true;
                    u |= cx;
                    v |= cy;
                    w |= cz;
                    if (u == a && v == b && w == c) return true;
                }
            }
        }
        a = u;
        b = v;
        c = w;
        return a != 0;
    }

    using Lists = Mask[10][10];
    Lists lists[11]{};

    // At least k-2 occurrences per colour in the core plus k centres.
    // A tight colour must take every edge that still lists it.
    bool capacity(int k, Lists& m) const {
        Mask one = bit(15 - doubles) - 1, two = bit(doubles) - 1;
        Mask three = 0, four = 0, five = 0;
        auto add = [&](Mask a) {
            five |= four & a;
            four |= three & a;
            three |= two & a;
            two |= one & a;
            one |= a;
        };
        for (int i = 0; i < k; ++i) {
            add(stars[chosen[i]].used);
            for (int j = 0; j < i; ++j) add(m[i][j]);
        }
        // The longer zero- and one-double searches only need level four.
        if ((k == 3 ? one : k == 4 ? two : k == 5 ? three : four) != all) return false;
        Mask tight = all ^ (k == 3 ? two : k == 4 ? three : k == 5 ? four : five);
        Mask forced[10]{};
        int confined[10]{};
        for (int i = 1; i < k; ++i) for (int j = 0; j < i; ++j) {
            Mask& a = m[i][j];
            if (!a) return false;
            if (a & tight) {
                a &= tight;
                if (a & (a - 1)) return false;
            }
            if (a <= 3 && (++confined[i] > 2 || ++confined[j] > 2)) return false;
            if (!(a & (a - 1))) {
                if ((forced[i] | forced[j]) & a) return false;
                forced[i] |= a;
                forced[j] |= a;
            }
        }
        for (int i = 1; i < k; ++i) for (int j = 0; j < i; ++j) {
            Mask& a = m[i][j];
            if (a & (a - 1)) {
                a &= ~(forced[i] | forced[j]);
                if (!a) return false;
                if (!(a & (a - 1))) {
                    forced[i] |= a;
                    forced[j] |= a;
                }
            }
        }
        return true;
    }

    // While the first two stars stay fixed, remember the lists obtained
    // by trying a particular third star. They also bind later occurrences.
    struct Cached { int stamp = 0; Mask a = 0, b = 0, c = 0; };
    std::vector<Cached> third;
    int prefix = 0;

    bool extend(int n) {
        if (n <= 1) return true;
        int r = n - 1;
        auto& m = lists[n];
        for (int i = 0; i < r; ++i) {
            m[r][i] = join[chosen[r]][chosen[i]];
            for (int j = 0; j < i; ++j) m[i][j] = lists[n-1][i][j];
        }
        if (n == 2) return true;
        const Cached& t = third[chosen[r]];
        bool cached = n > 3 && t.stamp == prefix;
        if (cached) {
            m[1][0] &= t.a;
            m[r][0] &= t.b;
            m[r][1] &= t.c;
        }
        if (!capacity(n, m)) return false;
        if (doubles < 2) return true;
        for (int i = cached ? 2 : 1; i < r; ++i) for (int j = 0; j < i; ++j) {
            if (!triangle(chosen[r], chosen[i], chosen[j], m[r][i], m[r][j], m[i][j]))
                return false;
        }
        return capacity(n, m);
    }

    bool possible(int k, int need13, int need14, int start) {
        if (k == 2) ++prefix;
        int left = 9 - 2*doubles - k;  // places after this choice
        int words = int(candidates[k].size());
        // Each sequence is increasing. Visit possible third members in
        // reverse order to make their restrictions available for reuse.
        for (int offset = 0; offset < words - start; ++offset) {
            int w = k == 2 ? words - 1 - offset : start + offset;
            for (Word bits = candidates[k][w]; bits; ) {
                int j = k == 2 ? 63 - std::countl_zero(bits) : first(bits);
                Word vertex = Word(1) << j;
                bits ^= vertex;
                int u = 64*w + j;
                int p = stars[u].blanks;
                if ((need13 || need14) && !p) {
                    if (k == 2) continue;
                    return false;
                }
                int a = std::max(0, need13 - (p >> 1));
                int b = std::max(0, need14 - (p & 1));
                if (a > left || b > left || (p < 3 && a + b > left)) continue;
                if (!k && stars[u].key != stars[u].colour) continue;
                chosen[k] = u;
                if (!extend(k + 1)) {
                    if (k == 2) candidates[2][w] ^= vertex;
                    continue;
                }
                if (k == 2) {
                    auto& m = lists[3];
                    third[u] = {prefix, m[1][0], m[2][0], m[2][1]};
                }
                if (!left) return true;
                for (int q = w; q < words; ++q)
                    candidates[k+1][q] = candidates[k][q] & later[u][q];
                if (possible(k + 1, a, b, w)) return true;
            }
        }
        return false;
    }

    void check(int id, Mask prior) {
        const int expected[] = {20020,23997,25593,23462,26623,18514,26893,
                                19584,15000,7216,31408,14822,16844,7680};
        enumerate({}, core);
        assert(int(stars.size()) == expected[id-1]);
        std::erase_if(stars, [&](const Star& s) { return !allowed(s, prior); });
        normalize();
        int n = int(stars.size()), words = (n + 63) / 64, pairs = 0;
        for (Star& s : stars) for (int i = 0; i < 6; ++i) {
            s.to[s.colour[i]] = i;
            for (int t = 0; t < 10; ++t) if (cuts[t].local[i]) s.on[t] |= bit(s.colour[i]);
        }
        later.assign(n, Bits(words));
        for (auto& v : candidates) v.resize(words);
        for (int i = 0; i < n; ++i) {
            join.emplace_back(i);
            candidates[0][i/64] |= Word(1) << (i%64);
            for (int j = 0; j < i; ++j) {
                Mask m = options(stars[i], stars[j], false);
                if (doubles == 2) {
                    assert((prior & 28672) == 28672);
                    for (int t = 0; t < 10 && m; ++t)
                        m = cuts[t].filter(m, stars[i], stars[j], t, prior);
                }
                if ((i*n+j) % 4093 == 0)
                    assert(m == direct(stars[i], stars[j], doubles == 2 ? prior : 0));
                if (m) {
                    ++pairs;
                    join[i][j] = m;
                    later[j][i/64] |= Word(1) << (i%64);
                }
            }
        }
        std::cout << "row " << id << "  " << expected[id-1] << " stars, "
                  << n << " retained, " << pairs << " pairs" << std::flush;
        third.resize(n);
        if (doubles == 2) prepare();
        int need = doubles ? 6 - 2*doubles : 0;
        assert(!possible(0, doubles == 2 ? need : 0, need, 0));
        std::cout << ", excluded" << std::endl;
    }
};

int main(int argc, char** argv) {
    initPatterns();
    initCosts();
    int only = argc == 2 ? std::stoi(argv[1]) : 0;
    Mask prior = 0;
    for (int id : {14,12,13,10,9,1,6,8,11,5,7,4,2,3}) {
        if (!only || id == only) Search(rows[id-1]).check(id, prior);
        prior |= bit(id);
    }
    assert(argc <= 2 && (!only || (only > 0 && only <= 14 && (prior & bit(only)))));
}
