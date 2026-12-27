// Exclude a seven-set of weight 7 with exactly one exceptional vertex.
// Adapted from spokes.cpp. See one7.md for the assumptions and replay.
// Compile with C++20 and assertions enabled. Stages 0, 1 and 2 are
// successive cases. Each accepts an optional half-open index range.
// Default to eight ordinary vertices. Compile with -DORDINARY_COUNT=7
// for seven ordinary vertices and nine exceptions.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <string_view>
#include <iterator>
#include <cstdlib>

#ifdef NDEBUG
#error "This checker needs assertions."
#endif

#ifndef ORDINARY_COUNT
#define ORDINARY_COUNT 8
#endif
static_assert(ORDINARY_COUNT == 8 || ORDINARY_COUNT == 7);
constexpr bool sevenOrdinary = ORDINARY_COUNT == 7;
constexpr int outsideO = ORDINARY_COUNT - 6, outsideE = 9 - outsideO;
constexpr int w = 7, ordinary_min = 8, exceptional_min = 7;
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

// Each root has two words, five cuts per word. Each low 10-bit field holds 7j+y
// for its cut, where y=h-w. An illegal root double contributes 48 instead.
// The first word also holds h at bit 56. See the no-carry check in the note.
constexpr Word units = (1ULL << 40) + (1ULL << 30) + (1ULL << 20) + (1ULL << 10) + 1ULL;
constexpr Word high = 512 * units;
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
            maxj[h] = std::max(maxj[h], std::min(4, n-h-4));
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
        for (int i = 0; i < 7; ++i) {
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

using Base = std::array<int, 21>;
using Order = std::array<int, 7>;

int edge(int i, int j) {
    assert(i != j);
    if (i > j) std::swap(i, j);
    return j * (j - 1) / 2 + i;
}

// Compute the weight and the seven deletion weights.
struct Weights {
    int total = 0, after[7]{}, threes = 0;

    explicit Weights(const Frame& f) {
        for (Mask v : f.ends) {
            int t = count(v) / 2;
            if (t < 2) continue;
            total += t * (t - 1) / 2;
            for (; v; v &= v - 1) after[first(v)] -= t - 1;
        }
        for (int& d : after) {
            d += total;
            if (d == 3) ++threes;
        }
    }
};

Word compared = 0;

bool misses(const Frame& f, Mask roots) {
    Cost total;
    for (int c = 0; c < 15; ++c) {
        Mask v = f.ends[c];
        if (count(v) == 6) return true;
        if (count(v) == 4) total.add(*price[v][f.edge[c]]);
    }
    bool result = total.misses(roots, zero);
    if (++compared % 65537 == 0) assert(result == f.misses(roots));
    return result;
}

// For each vertex order preserving the required sorting, read edges
// from the original colouring and rename colours by first occurrence.
struct Canonical {
    const Base& input;
    int n;
    Order order{0,1,2,3,4,5,6}, key;
    Base best{};

    Canonical(const Base& b, int size, Order keys) : input(b), n(size), key(keys) {
        best.fill(21);
        std::sort(order.begin(),order.begin()+n,
                  [&](int i,int j) { return key[i] < key[j]; });
        visit(0);
    }

    void visit(int k) {
        if (k == n) {
            Base names{}, row{};
            int next = 0;
            for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
                int& name = names[input[edge(order[i],order[j])]];
                if (!name) name = ++next;
                row[edge(i,j)] = name - 1;
            }
            best = std::min(best, row);
            return;
        }
        assert(0 <= k && k < 7);
        for (int i = k; i < n && key[order[k]] == key[order[i]]; ++i) {
            std::swap(order[i],order[k]);
            visit(k+1);
            std::swap(order[i],order[k]);
        }
    }
};

// Start at a minimum-weight deletion. This is either a six-set of
// weight two (two doubles), or one of weight three (a triple or three
// doubles). Quotient by all vertex and colour permutations.
struct Bases {
    std::set<Base> six, seven;
    int presentations[3]{}, reps[3]{};
    Frame frame;
    int size[15]{};
    Base b{};

    Bases() {
        Mask ends[15]{};
        for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j)
            ends[edge(i,j)] = bit(i) | bit(j);
        std::vector<Mask> doubles;
        for (int i = 0; i < 15; ++i) for (int j = 0; j < i; ++j) {
            if (ends[i] & ends[j]) continue;
            doubles.push_back(bit(i) | bit(j));
            for (int k = 0; k < j; ++k) if (!(ends[k] & (ends[i] | ends[j])))
                record({bit(i) | bit(j) | bit(k), 0, 0});
        }
        for (Mask x : doubles) for (Mask y : doubles) if (x < y && !(x & y)) {
            record({x,y,0});
            for (Mask z : doubles) if (y < z && !((x | y) & z))
                record({x,y,z});
        }
        for (const Base& row : six) {
            b = row;
            frame = {};
            for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j)
                frame.add(b[edge(i,j)],bit(i) | bit(j));
            int used = 0;
            for (int c = 0; c < 15; ++c) {
                size[c] = count(frame.ends[c])/2;
                used += bool(size[c]);
            }
            extend(0,0,w-Weights(frame).total,used);
        }
        for (const Base& row : seven) {
            frame = {};
            for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j)
                frame.add(row[edge(i,j)],bit(i) | bit(j));
            ++reps[stage(frame)];
        }
    }

    static int stage(const Frame& f) {
        Weights wt(f);
        return wt.after[6] == 2 ? 0 : wt.threes == 7 ? 2 : 1;
    }

    void record(const std::array<Mask,3>& repeated) {
        Base row{};
        for (int i = 0; i < 15; ++i) row[i] = i;
        for (Mask v : repeated) if (v)
            for (Mask m = v; m; m &= m-1) row[first(m)] = first(v);
        six.insert(Canonical(row,6,{}).best);
    }

    void extend(int i, Mask seen, int left, int next) {
        if (i < 6) {
            for (int c = 0; c < 15 && c <= next; ++c) {
                if ((seen & bit(c)) || (frame.ends[c] & bit(i)) || size[c] > left) continue;
                b[edge(i,6)] = c;
                extend(i+1,seen | bit(c),left-size[c],next+int(c == next));
            }
            return;
        }
        if (left) return;
        Frame f = frame;
        for (int j = 0; j < 6; ++j) f.add(b[edge(j,6)],bit(j) | 64);
        Weights wt(f);
        assert(wt.total == w);
        int least = *std::min_element(wt.after,wt.after+7);
        if (least < 2 || least != wt.after[6]) return;
        for (int z = 0; z < 7; ++z) {
            // If the exceptional vertex z realizes the minimum, we
            // can take it to be the newly added vertex.
            if (wt.after[z] == least && z != 6) continue;
            if (!misses(f,127 ^ bit(z))) continue;
            int group = wt.after[z] == 2 ? 0 : least == 2 ? 1 : 2;
            ++presentations[group];
            Order keys{};
            for (int j = 0; j < 7; ++j) {
                keys[j] = 10 * wt.after[j];
                for (Mask m : f.ends) if (count(m) == 6 && (m & bit(j))) ++keys[j];
            }
            keys[z] = 100;
            seven.insert(Canonical(b,7,keys).best);
        }
    }
};

struct Cut {
    Frame frame;
    Mask used = 0, twice = 0;
    int a = 0, b = 0; // two omitted vertices in a five-cut

    void add(int c, Mask e) {
        frame.add(c,e);
        twice |= used & bit(c);
        used |= bit(c);
    }
};

struct Star {
    Ends colour{}, to{};
    Mask used = 0;
    std::uint16_t projection[21]{};
    int r = 0;
    Mask credit = 0;
    bool exceptional = false;
};

struct Stats {
    Word singles = 0, pairs = 0, ordinary = 0, exceptional = 0;
    Word pivots = 0, remaining = 0, cap = 0, base = 0;
    Word coverage[10]{}, checks[10]{};
};

using List = std::vector<int>;
struct Pool {
    std::vector<Star> stars;
};

struct Search {
    Stats& stats;
    int size[15]{}, rem[7]{};
    Mask at[7]{}, bySize[4]{};
    Cut six[7], five[21];
    Frame root;
    Pool pivots, ordinary, exceptional;
    int g[7][7]{};
    int tight = 0, stage = -1;

    Search(const Base& b, Stats& out) : stats(out) {
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            int c = g[i][j] = b[edge(i,j)];
            ++size[c];
            at[i] |= bit(c);
            at[j] |= bit(c);
            root.add(c,bit(i) | bit(j));
            for (int t = 0; t < 7; ++t)
                if (t != i && t != j) six[t].add(c,bit(i) | bit(j));
        }
        assert(Weights(root).total == w);
        stage = Bases::stage(root);
        for (int c = 0; c < 15; ++c) bySize[size[c]] |= bit(c);
        for (int i = 0; i < 7; ++i) {
            rem[i] = Weights(six[i].frame).total;
            tight += rem[i] == 2 && i < 6;
            assert(rem[i] >= 2);
        }
        int k = 0;
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            Cut& q = five[k++];
            q.a = i;
            q.b = j;
            for (int r = 0; r < 7; ++r) if (i != r && j != r) {
                for (int t = 0; t < r; ++t)
                    if (i != t && j != t) q.add(g[r][t],bit(r) | bit(t));
            }
        }
    }

    // Test all six-subsets having one added centre, then all seven-sets.
    bool single(Star& a) const {
        int cnt[7]{};
        a.credit = 0;
        for (int k = 0; k < 21; ++k) {
            const Cut& q = five[k];
            Mask x = a.used ^ bit(a.colour[q.a]) ^ bit(a.colour[q.b]);
            int value = count(q.twice | (q.used & x)) + 2*count(q.twice & x);
            int exceptional = (q.a != 6) + a.exceptional;
            // In the seven-ordinary case a distant one-exception six-set
            // can still have weight two at stage 2.
            if (value < (sevenOrdinary ? (exceptional == 0 && stage > 0 ? 3 : 2)
                                       : (exceptional < stage ? 3 : 2))) return false;
            if (value == 2 && exceptional == 1) { ++cnt[q.a]; ++cnt[q.b]; }
            a.projection[k] = x;
        }
        for (int t = 0; t < 7; ++t) {
            const Cut& q = six[t];
            Mask x = a.used ^ bit(a.colour[t]);
            int exc = (t != 6) + a.exceptional;
            int excess = rem[t] + a.r - size[a.colour[t]] - count(a.used & at[t]) - 7;
            if (rem[t] == 2 && (sevenOrdinary || t != 6)) {
                if constexpr (sevenOrdinary) {
                    int spend = excess - int(t == 6 && !a.exceptional);
                    assert(spend >= 0 && spend <= 2 - int(t == 6));
                    a.credit |= Mask(spend) << (3*t);
                } else {
                    assert(excess >= 0 && excess <= 2);
                    a.credit |= Mask(excess) << (3*t);
                }
            }
            // Enforce maximality only on eligible replacements.
            if (exc == 1 && excess == 0 && (stage != 0 || t == 6) &&
                    cnt[t] + int(rem[t] == 2 && t != 6) > tight) return false;
            // A triple either uses the new centre or lies in the retained six.
            if ((x & q.twice) || rem[t] > count(q.twice)) continue;
            Cost total;
            for (Mask m = q.twice | (x & q.used); m; m &= m-1) {
                int c = first(m);
                Mask v = q.frame.ends[c];
                if (x & bit(c)) v |= bit(t) | bit(a.to[c]);
                total.add(*price[v][q.frame.edge[c]]);
            }
            if (!total.misses((63 | bit(t)) ^ (a.exceptional ? bit(t) : 0),zero)) return false;
        }
        return true;
    }

    bool direct(const Star& a) const {
        for (const Cut& q : five) {
            Frame f = q.frame;
            for (int i = 0; i < 7; ++i) if (i != q.a && i != q.b)
                f.add(a.colour[i],bit(q.a) | bit(i));
            if (Weights(f).total < (sevenOrdinary ?
                    (((q.a != 6) + a.exceptional) == 0 && stage > 0 ? 3 : 2) :
                    (((q.a != 6) + a.exceptional) < stage ? 3 : 2))) return false;
        }
        for (int t = 0; t < 7; ++t) {
            Frame f = six[t].frame;
            for (int i = 0; i < 7; ++i) if (i != t)
                f.add(a.colour[i],bit(t) | bit(i));
            Weights wt(f);
            int exc = (t != 6) + a.exceptional;
            assert(wt.total >= (exc ? 7 : 8));
            if (exc == 1 && wt.total == 7 && (stage != 0 || t == 6)) {
                int c = 0;
                for (int v = 0; v < 6; ++v) if (wt.after[v] == 2) ++c;
                if (c > tight) return false;
            }
            if (!f.misses((63 | bit(t)) ^ (a.exceptional ? bit(t) : 0))) return false;
        }
        return true;
    }

    int priority[7]{};
    Mask allowed[7]{};

    void assign(Pool& pool, Star& a, Mask left, int k = 0) {
        if (k == 7) {
            bool ok = single(a);
            if (++stats.singles % 65537 == 0) assert(ok == direct(a));
            if (ok) pool.stars.push_back(a);
            return;
        }
        int i = priority[k];
        for (Mask m = allowed[i] & left; m; m &= m-1) {
            int c = first(m);
            a.colour[i] = c;
            a.to[c] = i;
            assign(pool,a,left ^ bit(c),k+1);
        }
    }

    // Select the set of spoke colours. Apply the one-replacement
    // inequality before assigning those colours to the seven positions.
    void generate(Pool& pool, bool e, int r) {
        Star a;
        a.exceptional = e;
        a.r = r;
        for (Mask m = 1; m <= all; ++m) if (count(m) == 7) {
            if (count(m & bySize[1]) + 2*count(m & bySize[2]) +
                    3*count(m & bySize[3]) != r) continue;
            bool ok = true;
            for (int i = 0; i < 7; ++i) {
                int max = rem[i] + r - 7 - count(at[i] & m);
                Mask x = 0;
                for (int t = 0; t <= 3; ++t)
                    if ((max-t >= (!e && i == 6)) && (!(e && r == 7) || t == max) &&
                        (rem[i] != 2 || (i == 6 ? (sevenOrdinary ? max-t <= 1 + !e : max-t == !e)
                                               : max-t <= 2))) x |= bySize[t];
                allowed[i] = x & m & ~at[i];
                if (!allowed[i]) { ok = false; break; }
                priority[i] = i;
            }
            if (!ok) continue;
            std::stable_sort(priority,priority+7,[&](int i, int j) {
                return count(allowed[i]) < count(allowed[j]);
            });
            a.used = m;
            assign(pool,a,m);
        }
    }

    // Test all seven-sets with two new centres. Their joining edge
    // cannot take a colour present on either star.
    Mask joins(const Star& a, const Star& b, Mask keep) const {
        for (int k = 0; k < 21 && keep; ++k) {
            const Cut& cut = five[k];
            Mask x = a.projection[k], y = b.projection[k];
            Mask p = cut.used, q = cut.twice;
            Mask triple = (q & (x | y)) | (p & x & y);
            Mask twice = q | (p & (x | y)) | (x & y);
            int exc = (cut.a != 6) + a.exceptional + b.exceptional;
            int target = exc == 0 ? 8 : exc == 3 ? 6 : 7;
            int delta = target - count(twice) - 2*count(triple);
            if (delta > 2) return 0;
            if (delta == 2) keep &= q;
            if (delta == 1) keep &= p;
            if (triple || !keep) continue;
            Mask u = bit(cut.a), v = bit(cut.b);
            Mask roots = (63 | u) ^ (a.exceptional ? u : 0) ^ (b.exceptional ? v : 0);
            Cost total;
            for (Mask m = twice; m; m &= m-1) {
                int c = first(m);
                Mask z = cut.frame.ends[c], ed = cut.frame.edge[c];
                if (x & bit(c)) {
                    ed = u | bit(a.to[c]);
                    z |= ed;
                }
                if (y & bit(c)) z |= v | bit(b.to[c]);
                total.add(*price[z][ed]);
            }
            if (total.misses(roots,extraOne)) continue;
            if (!total.misses(roots,zero)) keep &= p;
            for (Mask m = keep & p & ~q; m; m &= m-1) {
                int c = first(m);
                if (!total.misses(roots,*price[u | v | cut.frame.ends[c]][u | v]))
                    keep ^= bit(c);
            }
        }
        return keep;
    }

    Mask direct(const Star& a, const Star& b, Mask keep) const {
        for (const Cut& q : five) {
            Mask u = bit(q.a), v = bit(q.b);
            Frame f = q.frame;
            for (int i = 0; i < 7; ++i) if (i != q.a && i != q.b) {
                f.add(a.colour[i],u | bit(i));
                f.add(b.colour[i],v | bit(i));
            }
            for (Mask m = keep; m; m &= m-1) {
                Frame h = f;
                h.add(first(m),u | v);
                int exc = (q.a != 6) + a.exceptional + b.exceptional;
                if (Weights(h).total < (exc == 0 ? 8 : exc == 3 ? 6 : 7) ||
                        !h.misses((63 | u) ^ (a.exceptional ? u : 0) ^ (b.exceptional ? v : 0)))
                    keep ^= m & -m;
            }
            if (!keep) break;
        }
        return keep;
    }

    // Three-bit lanes. Position 6 has one unit to spend only in the
    // seven-ordinary case. The other weight-two deletions have two.
    static constexpr Mask creditOnes = ((1u << 21)-1)/7;
    static constexpr Mask creditOffset = creditOnes + (sevenOrdinary ? (1u << 18) : 0);

    // Return the entire list of joining colours, for the capacity test.
    Mask compatible(const Star& a, const Star& b) {
        if ((a.credit+b.credit+creditOffset) & (creditOnes << 2)) return 0;
        if (sevenOrdinary && !a.exceptional && !b.exceptional) return 0;
        for (int i = 0; i < 7; ++i) if (a.colour[i] == b.colour[i]) return 0;
        Mask keep = all & ~(a.used | b.used);
        // Lower bounds for the weight of the full nine-set.
        int target = a.exceptional && b.exceptional ? 24 :
                     sevenOrdinary || a.exceptional || b.exceptional ? 26 : 28;
        int fixed = w + a.r + b.r + count(a.used & b.used);
        for (Mask m = keep; m; m &= m-1)
            if (fixed + size[first(m)] < target) keep ^= m & -m;
        Mask result = joins(a,b,keep);
        if (++stats.pairs % 262147 == 0) assert(result == direct(a,b,keep));
        return result;
    }

    std::array<int,9> chosen{};
    const Star* chosenPtr[9]{};

    // A colour has at least k-1 edges on the 7+k vertices. The only
    // unknown edges are joins, whose possible colours were tested in pairs.
    bool capacity(int k) {
        int known[15]{}, options[15]{};
        Mask vertices[15]{};
        for (int c = 0; c < 15; ++c) known[c] = size[c];
        for (int i = 0; i < k; ++i) {
            for (int z = 0; z < 7; ++z) ++known[chosenPtr[i]->colour[z]];
            for (int j = 0; j < i; ++j) {
                Mask m = compatible(*chosenPtr[i],*chosenPtr[j]);
                assert(m);
                for (; m; m &= m-1) {
                    int c = first(m);
                    ++options[c];
                    vertices[c] |= bit(i) | bit(j);
                }
            }
        }
        for (int c = 0; c < 15; ++c)
            if (known[c] + std::min(options[c],count(vertices[c])/2) < k-1) return false;
        return true;
    }

    // Organize next-value stars by spoke position and colour. Optionally
    // require a role or zero excess at a particular tight six-set.
    struct Filter {
        int role, tightAt;
        std::vector<int> hits[7][15];
        int order[7][15]{};
    };
    std::vector<Filter> filters;
    std::vector<const Star*> take;
    std::vector<int> cache;
    int cacheKey = 0;

    void nextValues() {
        generate(ordinary,false,9);
        generate(exceptional,true,9);
        stats.ordinary += ordinary.stars.size();
        stats.exceptional += exceptional.stars.size();
        cache.assign(ordinary.stars.size()+exceptional.stars.size(),-1);
        for (const Pool* pool : {&ordinary,&exceptional})
            for (const auto& a : pool->stars) take.push_back(&a);
        for (int role = -1; role <= 1; ++role) for (int t = -1; t < 7; ++t) {
            if (t >= 0 && ((!sevenOrdinary && t == 6) || rem[t] != 2)) continue;
            Filter& f = filters.emplace_back();
            f.role = role;
            f.tightAt = t;
            for (int j = 0; j < int(take.size()); ++j) {
                const Star& a = *take[j];
                if (role >= 0 && a.exceptional != role) continue;
                if (t >= 0 && (a.credit & (7u << (3*t)))) continue;
                for (int i = 0; i < 7; ++i) f.hits[i][a.colour[i]].push_back(j);
            }
            for (int i = 0; i < 7; ++i) {
                for (int j = 0; j < 15; ++j) f.order[i][j] = j;
                std::sort(f.order[i],f.order[i]+15,[&](int a,int b) {
                    return f.hits[i][a].size() < f.hits[i][b].size();
                });
            }
        }
    }

    // At each position, fewer than slots unfilled colours can be missing
    // from the next-value stars still required. Each additional restriction
    // increases this bound by at most the remaining allowance for violations.
    bool cover(int k, int e, int slots, int left, Mask credit) {
        ++stats.coverage[k];
        if (left <= 0) {
            ++stats.cap;
            return capacity(k);
        }
        if (filters.empty()) nextValues();
        int best = int(take.size()) + 1, pos = -1;
        Mask chosenSlots = 0;
        const Filter* use = nullptr;
        Mask blocked[7]{};
        for (int i = 0; i < 7; ++i) {
            blocked[i] = at[i];
            for (int j = 0; j < k; ++j) blocked[i] |= bit(chosenPtr[j]->colour[i]);
        }
        for (const Filter& f : filters) {
            int s = slots;
            if (f.role == 1) s += outsideO-(k-e);
            if (f.role == 0) s += outsideE-e;
            if (f.tightAt >= 0)
                s += 2-(sevenOrdinary && f.tightAt == 6)-int((credit >> (3*f.tightAt)) & 7);
            if (s > 9-k) continue;
            for (int i = 0; i < 7; ++i) {
                Mask want = 0;
                int hits = 0;
                for (int c : f.order[i]) if (!(blocked[i] & bit(c))) {
                    hits += int(f.hits[i][c].size());
                    if (hits >= best) break;
                    want |= bit(c);
                    if (count(want) == s) {
                        best = hits;
                        pos = i;
                        chosenSlots = want;
                        use = &f;
                        break;
                    }
                }
            }
        }
        assert(pos >= 0 && use);
        for (Mask u = chosenSlots; u; u &= u-1) for (int j : use->hits[pos][first(u)]) {
            const Star& a = *take[j];
            if (a.exceptional ? e == outsideE : k-e == outsideO) continue;
            if ((a.credit+credit+creditOffset) & (creditOnes << 2)) continue;
            // Cache compatibility with the first chosen centre. Number
            // first centres by pivot index followed by next-value index.
            if (k >= 1) {
                if (cache[j] < 0 || cache[j]/2 != cacheKey)
                    cache[j] = 2*cacheKey + int(bool(compatible(a,*chosenPtr[0])));
                if (!(cache[j] & 1)) continue;
            } else cacheKey = int(pivots.stars.size()) + j;
            bool ok = true;
            for (int i = 1; i < k; ++i)
                if (!compatible(a,*chosenPtr[i])) { ok = false; break; }
            if (!ok) continue;
            chosenPtr[k] = &a;
            if (cover(k+1,e+a.exceptional,slots,left-1,credit+a.credit)) return true;
        }
        return false;
    }

    // Test this clique as the entire pivot set, then try all larger cliques.
    bool check(int k, int e, int d, const List& ids) {
        ++stats.checks[k];
        if (d >= 4) {
            Mask budget = 0;
            for (int i = 0; i < k; ++i) {
                chosenPtr[i] = &pivots.stars[chosen[i]];
                budget += chosenPtr[i]->credit;
                if ((budget+creditOffset) & (creditOnes << 2)) return false;
            }
            // At most d-4 further stars can have increment above nine.
            cacheKey = chosen[0];
            if (cover(k,e,d-3,13-k-d,budget)) return true;
        }
        for (int i = 0; i < int(ids.size()); ++i) {
            const Star& x = pivots.stars[ids[i]];
            if (x.exceptional ? e == outsideE : k-e == outsideO) continue;
            chosen[k] = ids[i];
            List next;
            for (int j = i+1; j < int(ids.size()); ++j)
                if (compatible(x,pivots.stars[ids[j]])) next.push_back(ids[j]);
            if (check(k+1,e+x.exceptional,d+9-x.r,next)) return true;
        }
        return false;
    }

    bool survives() {
        generate(pivots,false,ordinary_min);
        generate(pivots,true,exceptional_min);
        generate(pivots,true,8);
        stats.pivots += pivots.stars.size();
        List ids;
        for (int i = 0; i < int(pivots.stars.size()); ++i) ids.push_back(i);
        return check(0,0,0,ids);
    }
};

// Optional half-open interval of sorted representative indices.
bool readIndex(const char* arg, int& value) {
    std::string_view s(arg);
    auto result = std::from_chars(s.begin(),s.end(),value);
    return result.ec == std::errc{} && result.ptr == s.end();
}

int main(int argc, char** argv) {
    int stage, lo = 0, hi = 0;
    if ((argc != 2 && argc != 4) || !readIndex(argv[1],stage) || stage < 0 || stage > 2 ||
            (argc == 4 && (!readIndex(argv[2],lo) || !readIndex(argv[3],hi)))) {
        std::cerr << "usage: one7 stage [lo hi]\n";
        return EXIT_FAILURE;
    }
    initCosts();
    Bases data;
    Stats s;
    if (argc == 2) hi = data.reps[stage];
    if (lo < 0 || lo >= hi || hi > data.reps[stage]) return EXIT_FAILURE;
    std::cout << "stage " << stage << " six-sets " << data.six.size()
              << " presentations " << data.presentations[stage]
              << " reps " << data.reps[stage] << " interval [" << lo << "," << hi << ")"
              << std::endl;
    int i = 0;
    for (const Base& b : data.seven) {
        Search x(b,s);
        if (stage != x.stage) continue;
        int index = i++;
        if (index < lo || index >= hi) continue;
        ++s.base;
        if (x.survives()) {
            ++s.remaining;
            std::cout << "survivor " << index << std::endl;
        }
        if (s.base % 1000 == 0) std::cout << "tested " << s.base << std::endl;
    }
    assert(i == data.reps[stage] && s.base == Word(hi-lo));
    std::cout << "tested " << s.base << " pivots " << s.pivots
              << " further stars " << s.ordinary << " " << s.exceptional
              << " pair calls " << s.pairs << " capacity " << s.cap
              << " survivors " << s.remaining << "\n";
    for (int k = 1; k <= 9; ++k)
        if (s.checks[k] || s.coverage[k])
            std::cout << "size " << k << " low cliques " << s.checks[k]
                      << " coverage " << s.coverage[k] << "\n";
    return s.remaining ? EXIT_FAILURE : EXIT_SUCCESS;
}
