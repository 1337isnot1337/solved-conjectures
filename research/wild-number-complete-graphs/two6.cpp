// At least three winners on each seven-set of weight six.
// Adapted from one6.cpp with five specified roots. No exterior root is tested.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <utility>
#include <cstdlib>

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
                if (score <= 39 || n-h-j >= 4) return false;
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

// Ten fields of ten bits. Seven times j plus h-w. Illegal cuts receive a penalty of 48.
// The first word also holds h at bit 56.
constexpr Word units = 1ULL + (1ULL<<10) + (1ULL<<20) + (1ULL<<30) + (1ULL<<40);
constexpr Word high = 512 * units;
Word offset[16][7];

struct Cost {
    Word score[5][2]{};
    int n = 0;

    void add(const Cost& other) {
        n += other.n;
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < 2; ++j) score[i][j] += other.score[i][j];
    }

    bool misses(Mask roots, const Cost& other) const {
        int d = n + other.n;
        for (; roots; roots &= roots - 1) {
            int i = first(roots);
            Word a = score[i][0] + other.score[i][0];
            Word b = score[i][1] + other.score[i][1];
            int h = int(a >> 56);
            Word delta = offset[d][h];
            if (((a + delta) & (b + delta) & high) != high) return false;
            if (h == 4 && d == 6) {
                Word check = 508 * units;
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
            maxj[h] = std::max(maxj[h],std::min(n-h-4,4));
            int bound = h == 4 && n == 6 ? 2 : 7*maxj[h] + h;
            offset[n][h] = (511 - bound) * units;
        }
    }
    int used = 0;
    for (Mask a = 1; a < 128; ++a) for (Mask b = 1; b < a; ++b) {
        if (count(a) != 2 || count(b) != 2 || (a & b)) continue;
        Mask m = a | b;
        Cost& c = costs[used++];
        price[m][a] = price[m][b] = &c;
        c.n = 1;
        for (int i = 0; i < 5; ++i) {
            Mask z = bit(i), six = 127 ^ z;
            Mask opposite = (a & z) ? b : a;
            if (m & z) c.score[i][0] = Word(1) << 56;
            int k = 0;
            for (Mask u = six; u; u = (u - 1) & six) {
                Mask v = six ^ u;
                if (u > v || count(u) != 3) continue;
                int value = 0;
                if (m & z) {
                    if ((m ^ z) == u || (m ^ z) == v) value = 48;
                    else if (count(opposite & u) != 1) value = 1;
                } else if (count(m & u) == 2) value = 7;
                c.score[i][k/5] |= Word(value) << (10 * (k%5));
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
        if (p[6] < 5 || p[5] < 5 || degree[p[5]] > degree[p[6]]) continue;
        bool sorted = true;
        for (int i = 1; i < 5; ++i)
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
        // Place the exceptions last, independently of the initial six.
        Mask winners = 0;
        for (int z = 0; z < 7; ++z) if (!f.misses(bit(z))) winners |= bit(z);
        for (Mask ex = 1; ex <= 127; ++ex) if (count(ex) == 2 && !(winners & ~ex)) {
            auto relabel = [&](Mask v) {
                int z = 0, y = 5;
                Mask p = 0;
                for (int i = 0; i < 7; ++i) {
                    int j = (ex & bit(i)) ? y++ : z++;
                    if (v & bit(i)) p |= bit(j);
                }
                return p;
            };
            Pattern q{};
            for (int i = 0; i < 7; ++i)
                q[i] = encode(relabel(d[i] & 127), relabel(d[i] >> 7));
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

Cost rightSide[106];

struct Cut {
    Cost base;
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
    // One-based cost indices for doubles on a base edge and one spoke.
    // Store the spoke with centre 32, then use rightSide to switch to 64.
    std::uint8_t before[21][6]{};
    int weight = 0;
};

struct Stats {
    Word stars = 0, prefixes = 0, pairs = 0, singles = 0;
    Word low = 0, triangles = 0;
};

struct Search {
    // Six colours are doubled on the base.
    static constexpr int n = 6;
    Stats& stats;
    int g[7][7]{};
    Frame core;
    Cut six[7], five[21];
    Mask freeAt[7]{};
    std::vector<Star> rows;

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
        for (Cut& cut : five)
            for (Mask d = cut.twice; d; d &= d-1) {
                int c = first(d);
                cut.base.add(*price[cut.frame.ends[c]][cut.frame.edge[c]]);
            }
        std::stable_sort(five,five+21,[](const Cut& x,const Cut& y) {
            return count(x.twice)<count(y.twice);
        });
    }

    // Test one exterior centre against the base.
    void consider(Star& a, int r) {
        for (int i = 20; i >= 0; --i) {
            const Cut& cut = five[i];
            Mask x = a.used ^ bit(a.colour[cut.a]) ^ bit(a.colour[cut.b]);
            int colours = count(x | cut.used);
            if (colours == 15) return;
            if (colours == 14 && cut.a >= 5) return;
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
            Mask others = 31 & ~bit(t);
            if (sample) {
                Frame f = cut.frame;
                for (int i = 0; i < 7; ++i) if (i != t)
                    f.add(a.colour[i], bit(t) | bit(i));
                assert(total.misses(others,zero) == f.misses(others));
            }
            if (!total.misses(others,zero)) return;
        }
        for (int i = 0; i < 21; ++i) {
            const Cut& cut = five[i];
            Mask x = a.projection[i];
            int j = 0;
            if (x & cut.twice) continue;
            for (Mask d = cut.used & x; d; d &= d-1) {
                int c = first(d);
                Mask e = cut.frame.edge[c], m = cut.at[a.to[c]] | e;
                a.before[i][j++] = 1 + (price[m|32][e] - costs);
            }
            a.before[i][j] = 0;
        }
        stats.low += (r < 2);
        a.weight = 2-r;
        rows.push_back(a);
        ++stats.stars;
    }

    void enumerate(Star& a, int i = 0, int r = 0) {
        if (i == 7) {
            consider(a,r);
            return;
        }
        Mask possible = freeAt[i] & ~a.used;
        if (r == 2) possible &= ~(bit(n)-1);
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
            Cost total = cut.base;
            for (const auto* v = a.before[i]; *v; ++v) total.add(costs[*v-1]);
            for (const auto* v = b.before[i]; *v; ++v) total.add(rightSide[*v]);
            for (Mask d = x & y; d; d &= d-1) {
                int c = first(d);
                Mask e = 32 | cut.at[a.to[c]];
                total.add(*price[e | 64 | cut.at[b.to[c]]][e]);
            }
            Mask eligible = roots & ~(cut.at[5] | cut.at[6]);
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
                Mask eligible = roots & ~(cut.at[5] | cut.at[6]);
                if (!g.misses(eligible))
                    keep ^= s & -s;
            }
        }
        return keep;
    }

    Mask options(const Star& a, const Star& b) {
        for (int i = 0; i < 7; ++i) if (a.colour[i] == b.colour[i]) return false;
        Mask keep = all & ~(a.used | b.used);
        Mask roots = 31;
        Mask result = joins(a,b,keep,roots);
        if (++stats.pairs % 262147 == 0) assert(result == direct(a,b,keep,roots));
        return result;
    }

    using List = std::vector<const Star*>;
    const Star* chosen[4]{};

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
                if (!f.misses(31 & ~w)) {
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

    List slot[7][15], light;
    std::vector<int> memo;
    int marker = 0;
    std::vector<std::pair<int,int>> order;

    // Cache pair compatibility with the first chosen star until it changes.
    bool fits(const Star& a, int k) {
        int& entry = memo[&a-rows.data()];
        if (entry == -marker) return false;
        if (entry != marker) {
            entry = options(*chosen[0],a) ? marker : -marker;
            if (entry < 0) return false;
        }
        for (int i = 1; i < k; ++i) if (!options(*chosen[i],a)) return false;
        return true;
    }

    bool fill(int k, const List& list) {
        ++stats.prefixes;
        if (k >= 3 && (!capacity(k) || !triangles(k))) return false;
        if (k == 4) return true;
        for (size_t i = 0; i < list.size(); ++i) {
            if (int(list.size()-i) < 4-k) break;
            const Star& a = *list[i];
            chosen[k] = &a;
            List next;
            if (k < 3) for (size_t j = i+1; j < list.size(); ++j)
                if (options(a,*list[j])) next.push_back(list[j]);
            if (fill(k+1,next)) return true;
        }
        return false;
    }

    // After fixing all low stars with total deficit d, at most d
    // remaining stars can reach three hits. To force 4-k level stars
    // choose 4-k+d open colours at a single position.
    bool test(int k, int d) {
        if (d > 5) return true;  // Too few guaranteed level stars.
        Mask open[7];
        for (int i = 0; i < 7; ++i) {
            open[i] = freeAt[i];
            for (int j = 0; j < k; ++j) {
                assert(open[i] & bit(chosen[j]->colour[i]));
                open[i] ^= bit(chosen[j]->colour[i]);
            }
        }
        int need = 4-k+d, cost[7]{}, taken[7]{}, best = 1<<30, who = -1;
        Mask sets[7]{};
        for (auto [i,c] : order) if ((open[i] & bit(c)) && taken[i] < need) {
            sets[i] |= bit(c);
            cost[i] += int(slot[i][c].size());
            if (++taken[i] == need && cost[i] < best) {
                who = i;
                best = cost[i];
            }
        }
        assert(who >= 0 && count(sets[who]) == need);
        List next;
        int missing = 0;
        for (Mask m = sets[who]; m; m &= m-1) {
            auto old = next.size();
            for (auto s : slot[who][first(m)]) if (fits(*s,k)) next.push_back(s);
            if (old == next.size() && ++missing > d) return false;
        }
        return fill(k,next);
    }

    // Enumerate nonempty pairwise compatible low sets, stopping at four.
    // At each shorter prefix also try taking no further low stars.
    bool low(int k, int d, const List& lowlist) {
        if (k >= 3 && (!capacity(k) || !triangles(k))) return false;
        if (k == 4) return true;
        if (k > 0 && test(k,d)) return true;
        for (size_t i = 0; i < lowlist.size(); ++i) {
            const Star& a = *lowlist[i];
            chosen[k] = &a;
            if (k == 0) ++marker;
            List next;
            for (size_t j = i+1; j < lowlist.size(); ++j)
                if (options(a,*lowlist[j])) next.push_back(lowlist[j]);
            if (low(k+1,d+a.weight,next)) return true;
        }
        return false;
    }

    bool survives() {
        Star a;
        enumerate(a);
        memo.resize(rows.size());
        for (const Star& s : rows) {
            if (s.weight) light.push_back(&s);
            else for (int i = 0; i < 7; ++i) slot[i][s.colour[i]].push_back(&s);
        }
        for (int i = 0; i < 7; ++i)
            for (Mask m = freeAt[i]; m; m &= m-1) order.emplace_back(i,first(m));
        std::sort(order.begin(),order.end(),[&](auto x, auto y) {
            auto p = slot[x.first][x.second].size(), q = slot[y.first][y.second].size();
            return p != q ? p < q : x < y;
        });
        if (low(0,0,light)) return true;
        // With no low stars every slot must receive a level star.
        auto [i,c] = order.front();
        for (auto s : slot[i][c]) {
            chosen[0] = s;
            ++marker;
            if (test(1,0)) return true;
        }
        return false;
    }
};

int main() {
    initCosts();
    for (Mask e = 0; e < 32; ++e) if (count(e) == 2)
        for (Mask u = 1; u < 32; u <<= 1) if (!(e & u))
            rightSide[1+(price[32|e|u][e]-costs)] = *price[64|e|u][e];
    Bases bases;
    Stats stats;
    std::cout << "Presentations " << bases.raw << " representatives "
              << bases.patterns.size() << std::endl;
    int alive = 0, index = 0;
    for (const Pattern& d : bases.patterns) {
        ++index;
        Search s(d,stats);
        if (s.survives()) {
            std::cout << "Surviving representative " << index << std::endl;
            ++alive;
        }
#ifdef PROGRESS
        if (index%25 == 0)
            std::cerr << "Bases " << index << " stars " << stats.stars
                      << " pairs " << stats.pairs << " survivors " << alive << std::endl;
#endif
    }
    std::cout << "Stars " << stats.stars << " low stars " << stats.low
              << " pair checks " << stats.pairs << " fill calls " << stats.prefixes
              << " triangle checks " << stats.triangles << " survivors " << alive << std::endl;
    if (alive) return EXIT_FAILURE;
}
