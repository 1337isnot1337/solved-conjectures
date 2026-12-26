// The two ordinary-core extensions, with no restrictions outside the base.
// See ordinary.md. Reuses the local tests and packed costs from four.cpp
// and rootcount.cpp, restricting candidate roots to retained base vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>

#ifdef NDEBUG
#error "This checker needs assertions."
#endif

using Mask = unsigned;
using Word = std::uint64_t;
using Ends = std::array<std::uint8_t, 15>;
constexpr Mask bit(int i) { return 1u << i; }
constexpr Mask all = bit(15) - 1;
int count(Word m) { return std::popcount(m); }
int first(Word m) { return std::countr_zero(m); }

// On seven vertices, record both the union of the endpoints in each
// colour and the endpoints of one of its edges.
struct Frame {
    Ends ends{}, edge{};

    void add(int c, Mask m) {
        assert(!(ends[c] & m));
        ends[c] |= m;
        edge[c] = m;
    }

    bool misses(Mask roots) const {
        int n = 0;
        for (Mask m : ends) {
            if (count(m) == 6) return true;
            if (count(m) == 4) ++n;
        }
        for (Mask u = roots; u; u &= u - 1) {
            Mask z = u & -u, six = 127 ^ z;
            int narrow = 0;
            for (Mask a = six; a; a = (a - 1) & six) {
                Mask b = six ^ a;
                if (a > b || count(a) != 3) continue;
                bool legal = true;
                int h = 0, j = 0, w = 0;
                for (int c = 0; c < 15; ++c) {
                    Mask m = ends[c];
                    if (count(m) != 4) continue;
                    if (m & z) {
                        if ((m ^ z) == a || (m ^ z) == b) legal = false;
                        ++h;
                        Mask opposite = (edge[c] & z) ? m ^ edge[c] : edge[c];
                        if (count(opposite & a) == 1) ++w;
                    } else if (count(m & a) == 2) ++j;
                }
                if (!legal) continue;
                int score = 36 + h + 3*j;
                if (score <= 39 || (score <= 43 && n-h-j >= 4)) return false;
                if (score == 40) {
                    if (h == 1 || n > 6 || w >= 2) return false;
                    if (w == 1 && ++narrow >= 2) return false;
                }
                if ((score == 41 && j == 1) || (score == 42 && j == 2)) return false;
            }
        }
        return true;
    }
};

// Each root has two words, five cuts per word. Each low byte holds 7j+y
// for its cut, where y=h-w. An illegal root double contributes 16 instead.
// The first word also holds h at bit 48. See the no-carry check in the note.
constexpr Word units = 0x0101010101ULL;
constexpr Word high = 128 * units;
Word offset[16][7];

struct Cost {
    Word score[7][2]{};
    int n = 0;

    void add(const Cost& other) {
        n += other.n;
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < 2; ++j) score[i][j] += other.score[i][j];
    }

    bool misses(Mask roots, const Cost& other) const {
        int d = n + other.n;
        for (; roots; roots &= roots - 1) {
            int i = first(roots);
            Word a = score[i][0] + other.score[i][0];
            Word b = score[i][1] + other.score[i][1];
            int h = int(a >> 48);
            Word delta = offset[d][h];
            if (((a + delta) & (b + delta) & high) != high) return false;
            if (h == 4 && d == 6) {
                Word check = 124 * units;
                if (count(~(a + check) & high) + count(~(b + check) & high) >= 2)
                    return false;
            }
        }
        return true;
    }
};

Cost costs[105];
const Cost *price[128][128];  // four endpoints, then either edge
const Cost zero{};
const Cost extraOne{{},1};

void initCosts() {
    for (int n = 0; n < 16; ++n) {
        int maxj[] = {2, n >= 7 ? 2 : 1, 1, n >= 8 ? 1 : 0,
                      n >= 9 ? 1 : n >= 7 ? 0 : -1,
                      n >= 9 ? 0 : -1, n >= 10 ? 0 : -1};
        for (int h = 0; h <= 6; ++h) {
            int bound = h == 4 && n == 6 ? 2 : 7*maxj[h] + h;
            offset[n][h] = (127 - bound) * units;
        }
    }
    int used = 0;
    for (Mask a = 1; a < 128; ++a) for (Mask b = 1; b < a; ++b) {
        if (count(a) != 2 || count(b) != 2 || (a & b)) continue;
        Mask m = a | b;
        Cost& c = costs[used++];
        price[m][a] = price[m][b] = &c;
        c.n = 1;
        for (int i = 0; i < 7; ++i) {
            Mask z = bit(i), six = 127 ^ z;
            Mask opposite = (a & z) ? b : a;
            if (m & z) c.score[i][0] = Word(1) << 48;
            int k = 0;
            for (Mask u = six; u; u = (u - 1) & six) {
                Mask v = six ^ u;
                if (u > v || count(u) != 3) continue;
                int value = 0;
                if (m & z) {
                    if ((m ^ z) == u || (m ^ z) == v) value = 16;
                    else if (count(opposite & u) != 1) value = 1;
                } else if (count(m & u) == 2) value = 7;
                c.score[i][k/5] |= Word(value) << (8 * (k%5));
                ++k;
            }
            assert(k == 10);
        }
    }
    assert(used == 105);
}

// An unordered pair of disjoint edges represents each repeated colour.
// Relabel the vertices in order of nondecreasing incidence with these pairs.
using Pattern = std::array<Mask, 7>; // one padding zero for n=6
using Seven = std::array<int, 7>;
Mask encode(Mask a, Mask b) { return std::min(a,b) + 128 * std::max(a,b); }

Pattern canonical(const Pattern& d) {
    int degree[7]{};
    for (Mask v : d) for (int i = 0; i < 7; ++i)
        if ((v | (v >> 7)) & bit(i)) ++degree[i];
    Pattern best{};
    best.fill(1u << 16);
    Seven p{0,1,2,3,4,5,6};
    do {
        bool sorted = true;
        for (int i = 1; i < 7; ++i)
            if (degree[p[i-1]] > degree[p[i]]) sorted = false;
        if (!sorted) continue;
        Pattern z{};
        for (int k = 0; k < 7; ++k) {
            Mask a = 0, b = 0;
            for (int i = 0; i < 7; ++i) {
                if (d[k] & bit(p[i])) a |= bit(i);
                if (d[k] & bit(p[i]+7)) b |= bit(i);
            }
            z[k] = encode(a,b);
        }
        std::sort(z.begin(), z.end());
        best = std::min(best,z);
    } while (std::next_permutation(p.begin(),p.end()));
    return best;
}

struct Bases {
    std::set<Pattern> patterns[8];
    int raw[8]{};

    void extend(Frame f, int i, Mask used) {
        if (i < 6) {
            for (int c = 2; c < 15; ++c) {
                if ((used & bit(c)) || (f.ends[c] & bit(i))) continue;
                Frame next = f;
                next.add(c, bit(i) | 64);
                extend(next, i+1, used | bit(c));
            }
            return;
        }
        if (!(used & (bit(13) | bit(14)))) return;
        Pattern d{};
        int k = 0;
        for (int c = 0; c < 15; ++c) if (count(f.ends[c]) == 4) {
            assert(k < 7);
            d[k++] = encode(f.edge[c], f.ends[c] ^ f.edge[c]);
        }
        assert(k == 6 || k == 7);
        int left[7]{};
        for (int t = 0; t < 7; ++t) {
            for (Mask v : d) if (v && !((v | (v >> 7)) & bit(t))) ++left[t];
            if (left[t] < 2) return;
        }
        if (f.misses(127)) {
            ++raw[k];
            patterns[k].insert(canonical(d));
        }
    }

    Bases() {
        for (Mask second : {encode(5,10), encode(5,18), encode(5,48), encode(17,36)}) {
            Frame f;
            int next = 2;
            for (int i = 1; i < 6; ++i) for (int j = 0; j < i; ++j) {
                Mask e = bit(i) | bit(j);
                int c = (e == 3 || e == 12) ? 0 :
                    (e == (second & 127) || e == (second >> 7)) ? 1 : next++;
                f.add(c,e);
            }
            assert(next == 13);
            extend(f,0,0);
        }
    }
};

struct Cut {
    Frame frame;
    Mask used = 0, twice = 0;
    int a = 0, b = 0; // two omitted vertices in a five-cut
    Mask at[7]{};     // local bit of each retained vertex

    void add(int c, Mask e) {
        frame.add(c,e);
        twice |= used & bit(c);
        used |= bit(c);
    }
};

struct Star {
    Seven colour{};
    Ends to{}; // original vertex of each spoke
    Mask used = 0;
    std::uint16_t projection[21]{};
    int r = 0;
    bool carries() const { return used & bit(14); }
};

struct Stats {
    Word stars[4]{}, prefixes = 0, pairs = 0, singles = 0;
    Word terminal[10]{}, survivors = 0;
};

struct Search {
    int n;
    Stats& stats;
    int g[7][7]{};
    Frame core;
    Cut six[7], five[21];
    Mask freeAt[7]{};
    std::vector<Star> rows[4];

    Search(int doubles, const Pattern& d, Stats& out) : n(doubles), stats(out) {
        int next = n;
        for (int i = 1; i < 7; ++i) for (int j = 0; j < i; ++j) {
            Mask e = bit(i) | bit(j);
            int c = -1;
            for (int l = 0; l < n; ++l)
                if ((d[6-l] >> 7) == e || (d[6-l] & 127) == e) c = l;
            if (c < 0) c = next++;
            g[i][j] = c;
            core.add(c,e);
            for (int t = 0; t < 7; ++t) if (!(e & bit(t))) six[t].add(c,e);
        }
        assert(next == 21-n);
        for (int i = 0; i < 7; ++i) for (int c = 0; c < 15; ++c)
            if (!(core.ends[c] & bit(i))) freeAt[i] |= bit(c);
        int k = 0;
        for (int a = 1; a < 7; ++a) for (int b = 0; b < a; ++b) {
            Cut& cut = five[k++];
            cut.a = a; cut.b = b;
            int t = 0;
            for (int i = 0; i < 7; ++i) if (i != a && i != b) {
                cut.at[i] = bit(t++);
                for (int j = 0; j < i; ++j) if (j != a && j != b)
                    cut.add(g[i][j], cut.at[i] | cut.at[j]);
            }
        }
    }

    // Test six-sets with five base vertices, then seven-sets with six.
    void consider(Star& a, int r) {
        for (int i = 20; i >= 0; --i) {
            const Cut& cut = five[i];
            Mask x = a.used ^ bit(a.colour[cut.a]) ^ bit(a.colour[cut.b]);
            int colours = count(x | cut.used);
            if (colours >= 14) return;
            a.projection[i] = x;
        }
        bool sample = (++stats.singles % 65537 == 0);
        for (int t = 6; t >= 0; --t) {
            const Cut& cut = six[t];
            Mask x = a.used ^ bit(a.colour[t]);
            if (x & cut.twice) continue;
            Cost total;
            for (Mask d = cut.twice | (cut.used & x); d; d &= d-1) {
                int c = first(d);
                Mask m = cut.frame.ends[c];
                if (x & bit(c)) m |= bit(t) | bit(a.to[c]);
                total.add(*price[m][cut.frame.edge[c]]);
            }
            Mask others = 127 ^ bit(t);
            if (sample) {
                Frame f = cut.frame;
                for (int i = 0; i < 7; ++i) if (i != t)
                    f.add(a.colour[i], bit(t) | bit(i));
                assert(total.misses(others,zero) == f.misses(others));
            }
            if (!total.misses(others,zero)) return;
        }
        a.r = r;
        rows[r].push_back(a);
        ++stats.stars[r];
    }

    // Initially enumerate r <= 2. The optional extra pass uses r = 3 only.
    void enumerate(Star& a, int limit, int i, int r) {
        if (i == 7) {
            if (limit == 2 || r == 3) consider(a,r);
            return;
        }
        Mask possible = freeAt[i] & ~a.used;
        if (r == limit) possible &= ~(bit(n)-1);
        for (; possible; possible &= possible-1) {
            int c = first(possible);
            a.colour[i] = c;
            a.to[c] = i;
            a.used |= bit(c);
            enumerate(a, limit, i+1, r + (c<n));
            a.used ^= bit(c);
        }
    }

    // Join the two centres by a colour unused on their spokes. In the
    // induced seven-sets their local bits are 32 and 64 respectively.
    Mask joins(const Star& a, const Star& b, Mask keep, Mask roots) const {
        for (int i = 0; i < 21; ++i) {
            const Cut& cut = five[i];
            Mask x = a.projection[i], y = b.projection[i];
            Mask p = cut.used, q = cut.twice;
            if ((p & x & y) | (q & (x | y))) continue;
            Cost total;
            for (Mask d = q | (p & (x | y)) | (x & y); d; d &= d-1) {
                int c = first(d);
                Mask m = cut.frame.ends[c], e = cut.frame.edge[c];
                if (x & bit(c)) {
                    e = 32 | cut.at[a.to[c]];
                    m |= e;
                }
                if (y & bit(c)) m |= 64 | cut.at[b.to[c]];
                total.add(*price[m][e]);
            }
            if (total.misses(roots,extraOne)) continue;
            if (!total.misses(roots,zero)) keep &= p;
            for (Mask s = keep & p & ~q; s; s &= s-1) {
                int c = first(s);
                if (!total.misses(roots,*price[96 | cut.frame.ends[c]][96]))
                    keep ^= bit(c);
            }
            if (!keep) return 0;
        }
        return keep;
    }

    Mask direct(const Star& a, const Star& b, Mask keep, Mask roots) const {
        for (const Cut& cut : five) {
            Frame f = cut.frame;
            for (int i = 0; i < 7; ++i) if (cut.at[i]) {
                f.add(a.colour[i], 32 | cut.at[i]);
                f.add(b.colour[i], 64 | cut.at[i]);
            }
            for (Mask s = keep; s; s &= s-1) {
                Frame g = f;
                g.add(first(s),96);
                if (!g.misses(roots)) keep ^= s & -s;
            }
        }
        return keep;
    }

    Mask options(const Star& a, const Star& b) {
        for (int i = 0; i < 7; ++i) if (a.colour[i] == b.colour[i]) return false;
        Mask keep = all & ~(a.used | b.used);
        if (n == 7 && !a.carries() && !b.carries()) keep &= bit(14);
        Mask roots = 31;
        Mask result = joins(a,b,keep,roots);
        if (++stats.pairs % 262147 == 0) assert(result == direct(a,b,keep,roots));
        return result;
    }

    using List = std::vector<const Star*>;
    const Star* chosen[9]{};

    bool extra = false;

    // A pair reaching weight 6 still has to admit a third star with r <= 3.
    bool complete(int k) {
        ++stats.terminal[k];
        if (k != 2) return true;
        assert(n == 7 && chosen[0]->r == 0 && chosen[1]->r == 0);
        if (!extra) {
            Star a;
            enumerate(a,3,0,0);
            extra = true;
        }
        const Star& a = *chosen[0];
        const Star& b = *chosen[1];
        for (const auto& group : rows) for (const Star& c : group) {
            if (!a.carries() && !b.carries() && !c.carries()) continue;
            if (options(a,c) && options(b,c)) return true;
        }
        return false;
    }

    // Each candidate is compatible with the whole prefix. Stop as soon
    // as even the total weight of the remaining candidates is too small.
    bool seek(int k, int absent, int need, const List& candidates) {
        ++stats.prefixes;
        if (k == 9) return false;
        int total = 0;
        for (auto a : candidates) total += 3-a->r;
        for (int i = 0; i < int(candidates.size()); ++i) {
            if (total < need) break;
            const Star& a = *candidates[i];
            total -= 3-a.r;
            int missing = absent + (n == 7 && !a.carries());
            if (missing > 2) continue;
            chosen[k] = &a;
            int residual = need - (3-a.r);
            if (residual <= 0) {
                if (complete(k+1)) return true;
                continue;
            }
            List next;
            for (int j = i+1; j < int(candidates.size()); ++j) {
                const Star& b = *candidates[j];
                if (missing == 2 && !b.carries()) continue;
                if (options(a,b)) next.push_back(&b);
            }
            if (seek(k+1,missing,residual,next)) return true;
        }
        return false;
    }

    bool survives() {
        Star z;
        enumerate(z,2,0,0);
        List low;
        for (int r = 0; r <= 2; ++r) for (const Star& a : rows[r]) low.push_back(&a);
        if (n == 6) return seek(0,0,9,low);

        // With a star of r <= 1, take the first such star in the order
        // and seek the remaining weight among its later neighbours.
        for (int i = 0; i < int(low.size()) && low[i]->r <= 1; ++i) {
            const Star& a = *low[i];
            chosen[0] = &a;
            List next;
            for (int j = i+1; j < int(low.size()); ++j)
                if (options(a,*low[j])) next.push_back(low[j]);
            if (seek(1,!a.carries(),3+a.r,next)) return true;
        }

        // Otherwise at least four r = 2 carriers are required.
        List carriers;
        for (const Star& a : rows[2]) if (a.carries()) carriers.push_back(&a);
        return seek(0,0,4,carriers);
    }
};

int main() {
    initCosts();
    Bases bases;
    for (int n : {6,7}) {
        Stats stats;
        for (const Pattern& d : bases.patterns[n]) {
            Search search(n,d,stats);
            if (search.survives()) ++stats.survivors;
        }
        std::cout << "O" << n << " presentations " << bases.raw[n]
                  << " representatives " << bases.patterns[n].size() << " stars";
        for (Word x : stats.stars) std::cout << ' ' << x;
        std::cout << " prefixes " << stats.prefixes << " terminal";
        for (int k = 2; k <= 9; ++k) std::cout << ' ' << stats.terminal[k];
        std::cout << " survivors " << stats.survivors << std::endl;
        assert(stats.stars[2] > 0);
        assert(stats.survivors == 0);
    }
}
