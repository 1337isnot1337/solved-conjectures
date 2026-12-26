// A seven-set with one exception and weight six.
// The default is ten ordinary points. Use -DORDINARY=9 for nine.
// The direct scorer and packed costs are adapted from rootcount.cpp,
// now with all seven positions available as roots.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <string>
#include <cstdlib>

#ifdef NDEBUG
#error "This checker needs assertions."
#endif

#ifndef ORDINARY
#define ORDINARY 10
#endif
static_assert(ORDINARY == 9 || ORDINARY == 10);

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
        if (p[6] != 6) continue;
        bool sorted = true;
        for (int i = 1; i < 6; ++i)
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
    std::set<Pattern> patterns;
    int raw = 0;

    // Start with any six-set with exactly two doubles. The seventh
    // vertex must use both missing colours and avoid the doubles.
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
        if ((used & (bit(13) | bit(14))) != (bit(13) | bit(14))) return;
        Pattern d{};
        int k = 0;
        for (int c = 0; c < 15; ++c) if (count(f.ends[c]) == 4) {
            assert(k < 7);
            d[k++] = encode(f.edge[c], f.ends[c] ^ f.edge[c]);
        }
        assert(k == 6);
        int left[7]{};
        for (int t = 0; t < 7; ++t) {
            for (Mask v : d) if (v && !((v | (v >> 7)) & bit(t))) ++left[t];
            if (left[t] < 2) return;
        }
        // Place the sole exception last, independently of which
        // vertex was removed in choosing the initial six.
        for (int z = 0; z < 7; ++z) if (f.misses(127 ^ bit(z))) {
            auto swap = [&](Mask v) {
                return bool(v & bit(z)) == bool(v & 64) ? v : v ^ bit(z) ^ 64;
            };
            Pattern q{};
            for (int i = 0; i < 7; ++i)
                q[i] = encode(swap(d[i] & 127), swap(d[i] >> 7));
            ++raw;
            patterns.insert(canonical(q));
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
    bool exceptional = false;
    int weight = 0;
};

struct Stats {
    Word stars = 0, prefixes = 0, pairs = 0, singles = 0;
    Word extras = 0, triangles = 0;
};

struct Search {
    // One exception lies in the base. The nine exterior centres
    // account for 18 hits, so their total signed weight is 27-18-limit.
    static constexpr int n = 6, limit = 15 - ORDINARY, quota = 9 - limit;
    Stats& stats;
    int g[7][7]{};
    Frame core;
    Cut six[7], five[21];
    Mask freeAt[7]{};
    std::vector<Star> rows;
    bool extra = false;

    Search(const Pattern& d, Stats& out) : stats(out) {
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

    // Replace t by the centre of a single star. Return the two possibilities
    // separately, as a tuple may serve in either role.
    void consider(Star& a, int r) {
        Mask y = a.used ^ bit(a.colour[6]);
        int h = count(y & six[6].twice), m = count(y & ~six[6].used);
        int d = count(six[6].twice);
        bool normal = h + d >= m + 2;
        bool exceptional = r <= 1 || extra;
        if (!normal && !exceptional) return;
        for (int i = 20; i >= 0; --i) {
            const Cut& cut = five[i];
            Mask x = a.used ^ bit(a.colour[cut.a]) ^ bit(a.colour[cut.b]);
            int colours = count(x | cut.used);
            if (colours >= 14) return;
            // If d>=3 the d=2 family has already excluded ordinary cores.
            if (d >= 3 && cut.a == 6 && colours == 13 && !(x & cut.twice))
                normal = false;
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
            Mask others = 63 & ~bit(t);
            if (sample) {
                Frame f = cut.frame;
                for (int i = 0; i < 7; ++i) if (i != t)
                    f.add(a.colour[i], bit(t) | bit(i));
                for (Mask roots : {others | bit(t),others})
                    assert(total.misses(roots,zero) == f.misses(roots));
            }
            if (!total.misses(others,zero)) return;
            if (!total.misses(bit(t),zero)) normal = false;
            if (!normal && !exceptional) return;
        }
        if (extra) {
            a.exceptional = true;
            extension[r].push_back(a);
            ++stats.extras;
            return;
        }
        for (int e = 0; e <= 1; ++e) {
            if (!(e ? exceptional : normal)) continue;
            a.exceptional = e;
            a.weight = 3 - r - e;
            assert(a.weight > 0);
            rows.push_back(a);
            ++stats.stars;
        }
    }

    void enumerate(Star& a, int i = 0, int r = 0) {
        if (i == 7) {
            consider(a,r);
            return;
        }
        Mask possible = freeAt[i] & ~a.used;
        if (r == (extra ? 3 : 2)) possible &= ~(bit(n)-1);
        for (; possible; possible &= possible-1) {
            int c = first(possible);
            a.colour[i] = c;
            a.to[c] = i;
            a.used |= bit(c);
            enumerate(a, i+1, r + (c<n));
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
            Mask eligible = roots & ~cut.at[6];
            if (total.misses(eligible,extraOne)) continue;
            if (!total.misses(eligible,zero)) keep &= p;
            for (Mask s = keep & p & ~q; s; s &= s-1) {
                int c = first(s);
                if (!total.misses(eligible,*price[96 | cut.frame.ends[c]][96]))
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
                if (!g.misses(roots & ~cut.at[6]))
                    keep ^= s & -s;
            }
        }
        return keep;
    }

    Mask options(const Star& a, const Star& b) {
        for (int i = 0; i < 7; ++i) if (a.colour[i] == b.colour[i]) return false;
        Mask keep = all & ~(a.used | b.used);
        Mask roots = 127 ^ (a.exceptional ? 32 : 0) ^ (b.exceptional ? 64 : 0);
        Mask result = joins(a,b,keep,roots);
        if (++stats.pairs % 262147 == 0) assert(result == direct(a,b,keep,roots));
        return result;
    }

    using List = std::vector<const Star*>;
    const Star* chosen[9]{};

    // A matching has at least k-1 edges in U plus k chosen centres.
    // Upper-bound possible joins both by their number and by the number
    // of incident vertices divided by two.
    bool capacity(int k) {
        int known[15]{}, lists[15]{};
        Mask endpoints[15]{};
        for (int c = 0; c < 15; ++c) known[c] = count(core.ends[c])/2;
        for (int i = 0; i < k; ++i) {
            for (int c : chosen[i]->colour) ++known[c];
            for (int j = 0; j < i; ++j) {
                Mask m = options(*chosen[i],*chosen[j]);
                for (; m; m &= m-1) {
                    int c = first(m);
                    ++lists[c];
                    endpoints[c] |= bit(i) | bit(j);
                }
            }
        }
        for (int c = 0; c < 15; ++c)
            if (known[c] + std::min(lists[c],count(endpoints[c])/2) < k-1) return false;
        return true;
    }

    // For each three selected centres require a consistent colouring of
    // their joining triangle. Different triples can have different witnesses.
    bool supports(const Star& a, const Star& b, const Star& c) {
        Mask ab = options(a,b), ac = options(a,c), bc = options(b,c);
        for (Mask x = ab; x; x &= x-1)
        for (Mask y = ac & ~(x & -x); y; y &= y-1)
        for (Mask z = bc & ~((x & -x) | (y & -y)); z; z &= z-1) {
            bool ok = true;
            for (Mask w = 1; w < 128; ++w) if (count(w) == 3) {
                int i = first(w), j = first(w ^ bit(i)), l = first(w ^ bit(i) ^ bit(j));
                Frame f;
                f.add(first(x), bit(i) | bit(j));
                f.add(first(y), bit(i) | bit(l));
                f.add(first(z), bit(j) | bit(l));
                for (int r = 0; r < 7; ++r) if (!(w & bit(r))) {
                    f.add(a.colour[r], bit(i) | bit(r));
                    f.add(b.colour[r], bit(j) | bit(r));
                    f.add(c.colour[r], bit(l) | bit(r));
                    for (int t = 0; t < r; ++t) if (!(w & bit(t)))
                        f.add(g[r][t], bit(r) | bit(t));
                }
                int d = 0;
                bool triple = false;
                for (Mask end : f.ends) {
                    if (count(end) == 6) triple = true;
                    if (count(end) == 4) ++d;
                }
                if (triple) continue;
                Mask roots = 127 ^ (a.exceptional ? bit(i) : 0) ^
                    (b.exceptional ? bit(j) : 0) ^ (c.exceptional ? bit(l) : 0);
                roots &= ~(64 & ~w);
                if ((roots == 127 && d <= 7) || !f.misses(roots)) {
                    ok = false;
                    break;
                }
            }
            if (ok) return true;
        }
        return false;
    }

    bool triangles(int k) {
        ++stats.triangles;
        for (int i = 2; i < k; ++i) for (int j = 1; j < i; ++j)
            for (int h = 0; h < j; ++h)
                if (!supports(*chosen[i],*chosen[j],*chosen[h])) return false;
        return true;
    }

    std::vector<Star> extension[4];
    // Complete to four stars using the residual average. For these
    // additional stars we do not test wins at their centre.
    bool extend(int k, int sum) {
        if (!capacity(k) || !triangles(k)) return false;
        if (k >= 4) return true;
        if (!extra) {
            extra = true;
            Star a;
            enumerate(a);
        }
        int maxr = (18-sum)/(9-k);
        assert(maxr <= 3);
        for (int r = 0; r <= maxr; ++r) for (const Star& x : extension[r]) {
            bool ok = true;
            for (int i = 0; i < k; ++i)
                if (!options(x,*chosen[i])) { ok = false; break; }
            if (!ok) continue;
            chosen[k] = &x;
            if (extend(k+1,sum+r)) return true;
        }
        return false;
    }

    bool possible(int k, int exceptions, int sum, const List& candidates) {
        ++stats.prefixes;
        if (sum >= quota) return extend(k,3*k-sum-exceptions);
        for (int i = 0; i < int(candidates.size()); ++i) {
            const Star& a = *candidates[i];
            int exc = exceptions + a.exceptional;
            assert(exc <= limit);
            List next;
            int bound = sum + a.weight;
            for (int j = i+1; j < int(candidates.size()); ++j) {
                const Star& b = *candidates[j];
                if (exc == limit && b.exceptional) continue;
                if (options(a,b)) {
                    next.push_back(&b);
                    bound += b.weight;
                }
            }
            if (bound < quota) continue;
            chosen[k] = &a;
            if (possible(k+1,exc,sum+a.weight,next)) return true;
        }
        return false;
    }

    bool survives() {
        Star a;
        enumerate(a);
        List first;
        for (const Star& s : rows) first.push_back(&s);
        return possible(0,0,0,first);
    }
};

int main() {
    initCosts();
    Bases bases;
    Stats stats;
    std::cout << "Presentations " << bases.raw << " representatives "
              << bases.patterns.size() << std::endl;
    int alive = 0;
    for (const Pattern& d : bases.patterns) {
        Search s(d,stats);
        if (s.survives()) ++alive;
    }
    std::cout << "Stars " << stats.stars << " prefixes " << stats.prefixes
              << " extra stars " << stats.extras << " triangle checks " << stats.triangles
              << " survivors " << alive << std::endl;
    if (alive) return EXIT_FAILURE;
}
