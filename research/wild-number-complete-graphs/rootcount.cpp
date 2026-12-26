// Winning deletions inside a six-set using fourteen colours. See rootcount.md.
// Adapted from exchanges43.cpp. For the one-double base we can prescribe
// four candidate roots, prioritize stars using the absent colour, and
// calculate joins between other stars only as needed.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error "This checker needs assertions."
#endif

using Mask = unsigned;
using Word = std::uint64_t;
using Ends = std::array<std::uint8_t, 15>;
using Six = std::array<int, 6>;
using Bits = std::vector<Word>;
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
    Word score[6][2]{};
    int n = 0;

    void add(const Cost& other) {
        n += other.n;
        for (int i = 0; i < 6; ++i)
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
const Cost extraOne{{},1}, extraThree{{},3};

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
        for (int i = 0; i < 6; ++i) {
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

struct Star {
    Six colour{}, key{};
    Ends to{};  // bit of the old endpoint in each star colour
    Mask used = 0;
    bool carrier() const { return used & bit(14); }
};

struct Four {
    int v[4]{};
    Frame base;
    Mask roots = 0, present = 0, twice = 0;
};

struct Part {
    std::uint8_t edge[3][16]{};
    Mask used = 0;
};

struct Search {
    Mask roots;
    Six old[6]{};
    Frame core, five[6];
    Mask present[6]{}, twice[6]{};
    Four cuts[15];
    std::vector<Star> stars;
    std::vector<std::array<Part, 15>> parts;

    explicit Search(Mask omitted) : roots(63 ^ omitted) {
        int next = 1;
        for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j) {
            Mask e = bit(i) | bit(j);
            int c = (e == 3 || e == 12) ? 0 : next++;
            old[i][j] = old[j][i] = c;
            core.add(c, e);
            for (int t = 0; t < 6; ++t) if (!(e & bit(t))) {
                five[t].add(c, e);
                twice[t] |= present[t] & bit(c);
                present[t] |= bit(c);
            }
        }
        assert(next == 14);
        int k = 0;
        for (Mask m = 0; m < 64; ++m) if (count(m) == 4) {
            Four& cut = cuts[k++];
            int size = 0;
            for (int i = 0; i < 6; ++i) if (m & bit(i)) {
                int u = size++;
                cut.v[u] = i;
                if (roots & bit(i)) cut.roots |= bit(u);
                for (int j = 0; j < u; ++j) {
                    int c = old[i][cut.v[j]];
                    cut.base.add(c, bit(u) | bit(j));
                    cut.twice |= cut.present & bit(c);
                    cut.present |= bit(c);
                }
            }
        }
        assert(k == 15);
    }

    // Test single stars directly and compare with the packed test.
    int raw = 0;
    void enumerate(Star a, Frame f, int i) {
        if (i == 6) {
            Cost total;
            for (int c = 0; c < 15; ++c)
                if (count(f.ends[c]) == 4) total.add(*price[f.ends[c]][f.edge[c]]);
            bool miss = f.misses(roots);
            assert(miss == total.misses(roots, zero));
            if (!miss) return;
            ++raw;
            for (int t = 0; t < 6; ++t)
                if ((present[t] | (a.used ^ bit(a.colour[t]))) == all) return;
            stars.push_back(a);
            return;
        }
        for (int c = 1; c < 15; ++c) {
            if ((a.used & bit(c)) || (core.ends[c] & bit(i))) continue;
            a.used |= bit(c);
            a.to[c] = bit(i);
            a.colour[i] = c;
            Frame child = f;
            child.add(c, bit(i) | 64);
            enumerate(a, child, i + 1);
            a.to[c] = 0;
            a.used ^= bit(c);
        }
    }

    // Permute the base, keeping the doubled matching and the root set.
    void order() {
        Six p = {0,1,2,3,4,5};
        for (Star& a : stars) a.key = a.colour;
        do {
            if (old[p[0]][p[1]] || old[p[2]][p[3]]) continue;
            Mask image = 0;
            for (int i = 0; i < 6; ++i) if (roots & bit(i)) image |= bit(p[i]);
            if (image != roots) continue;
            int map[15]{};
            map[14] = 14;
            for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j)
                map[old[i][j]] = old[p[i]][p[j]];
            for (Star& a : stars) if (a.carrier()) {
                Six z{};
                for (int i = 0; i < 6; ++i) z[p[i]] = map[a.colour[i]];
                a.key = std::min(a.key, z);
            }
        } while (std::next_permutation(p.begin(), p.end()));
        std::sort(stars.begin(), stars.end(), [](const Star& a, const Star& b) {
            if (a.carrier() != b.carrier()) return a.carrier();
            if (a.key != b.key) return a.key < b.key;
            return a.colour < b.colour;
        });
    }

    // The two centres receive local bits 6 and t after omitting t.
    Mask options(const Star& a, const Star& b) const {
        for (int i = 0; i < 6; ++i) if (a.colour[i] == b.colour[i]) return 0;
        Mask keep = all ^ (a.used | b.used);
        for (int t = 0; t < 6 && keep; ++t) {
            Mask x = a.used ^ bit(a.colour[t]), y = b.used ^ bit(b.colour[t]);
            Mask p = present[t], q = twice[t], z = bit(t);
            if ((p & x & y) || (q & (x | y))) continue;
            Cost total;
            for (Mask dup = q | (p & (x | y)) | (x & y); dup; dup &= dup - 1) {
                int c = first(dup);
                Mask m = five[t].ends[c], e = five[t].edge[c];
                if (x & bit(c)) m |= a.to[c] | 64;
                if (y & bit(c)) m |= b.to[c] | z;
                if (!e) e = a.to[c] | 64;
                total.add(*price[m][e]);
            }
            Mask allowed = roots & ~z;
            if (total.misses(allowed, extraOne)) continue;
            if (!total.misses(allowed, zero)) keep &= p;
            for (Mask left = keep & p & ~q; left; left &= left - 1) {
                int c = first(left);
                if (!total.misses(allowed, *price[five[t].ends[c] | z | 64][z | 64]))
                    keep ^= bit(c);
            }
        }
        return keep;
    }

    Mask direct(const Star& a, const Star& b) const {
        for (int i = 0; i < 6; ++i) if (a.colour[i] == b.colour[i]) return 0;
        Mask keep = all ^ (a.used | b.used);
        for (int t = 0; t < 6 && keep; ++t) {
            Frame f = five[t];
            for (int i = 0; i < 6; ++i) if (i != t) {
                f.add(a.colour[i], bit(i) | 64);
                f.add(b.colour[i], bit(i) | bit(t));
            }
            for (Mask left = keep; left; left &= left - 1) {
                Frame g = f;
                g.add(first(left), bit(t) | 64);
                if (!g.misses(roots & ~bit(t))) keep ^= left & -left;
            }
        }
        return keep;
    }

    // The four retained base vertices are in positions 0..3. Precompute
    // each spoke for any of the three centre positions 4, 5 and 6.
    void project() {
        parts.resize(stars.size());
        for (int i = 0; i < int(stars.size()); ++i)
            for (int t = 0; t < 15; ++t) for (int j = 0; j < 4; ++j) {
                int c = stars[i].colour[cuts[t].v[j]];
                parts[i][t].used |= bit(c);
                for (int pos = 0; pos < 3; ++pos)
                    parts[i][t].edge[pos][c] = bit(j) | bit(4+pos);
            }
    }

    // x, y, z are lists for edges ij, ik, jk respectively. Accumulate
    // the surviving colours for short lists. On large products any one
    // supported assignment suffices and the original lists are kept.
    static bool collect(Mask x, Mask y, Mask z) {
        return count(x) * count(y) * count(z) <= 20;
    }

    bool supported(int i, int j, int k, Mask& x, Mask& y, Mask& z) const {
        Mask needed = bit(14) & ~(stars[i].used | stars[j].used | stars[k].used);
        if (needed & ~(x | y | z)) return false;
        struct Test {
            Cost cost;
            Ends ends;
            Mask roots;
        };
        Test tests[15];
        int size = 0, built = 0;
        auto possible = [&](int a, int b, int c) {
            for (int pos = 0; ; ++pos) {
                // Build the four-set tests lazily. The unjoined stars
                // contribute the same doubles for all assignments.
                while (pos == size) {
                    if (built == 15) return true;
                    int t = built++;
                    const Four& cut = cuts[t];
                    const Part &p = parts[i][t], &q = parts[j][t], &r = parts[k][t];
                    Mask one = p.used | q.used | r.used;
                    Mask two = (p.used & q.used) | (r.used & (p.used | q.used));
                    if ((cut.twice & one) || (cut.present & two) || (p.used & q.used & r.used))
                        continue;
                    Cost sum;
                    Mask dup = cut.twice | (cut.present & one) | two;
                    for (Mask left = dup; left; left &= left - 1) {
                        int d = first(left);
                        Mask m = cut.base.ends[d], e = cut.base.edge[d];
                        m |= p.edge[0][d] | q.edge[1][d] | r.edge[2][d];
                        if (!e) e = p.edge[0][d] ? p.edge[0][d] : q.edge[1][d];
                        sum.add(*price[m][e]);
                    }
                    if (sum.misses(cut.roots, extraThree)) continue;
                    Test& test = tests[size++];
                    test.cost = sum;
                    test.roots = cut.roots;
                    for (int d = 0; d < 15; ++d)
                        test.ends[d] = cut.base.ends[d] | p.edge[0][d] | q.edge[1][d] | r.edge[2][d];
                }
                const Test& test = tests[pos];
                const Ends& m = test.ends;
                if (count(m[a]) == 4 || count(m[b]) == 4 || count(m[c]) == 4) continue;
                Cost sum = test.cost;
                if (m[a]) sum.add(*price[m[a] | 48][48]);
                if (m[b]) sum.add(*price[m[b] | 80][80]);
                if (!sum.misses(test.roots, m[c] ? *price[m[c] | 96][96] : zero))
                    return false;
            }
        };
        Mask u = 0, v = 0, w = 0;
        bool shrink = collect(x,y,z);
        for (Mask a = x; a; a &= a - 1) {
            Mask ca = a & -a;
            for (Mask b = y & ~ca; b; b &= b - 1) {
                Mask cb = b & -b, last = z & ~(ca | cb);
                if (needed & ~(ca | cb)) last &= needed;
                for (Mask c = last; c; c &= c - 1) {
                    Mask cc = c & -c;
                    if ((u & ca) && (v & cb) && (w & cc)) continue;
                    if (!possible(first(a), first(b), first(c))) continue;
                    if (!shrink) return true;
                    u |= ca;
                    v |= cb;
                    w |= cc;
                    if (u == x && v == y && w == z) return true;
                }
            }
        }
        if (!u) return false;
        x = u;
        y = v;
        z = w;
        return true;
    }

    // Direct replay of a sampled triangle, using the individual edges.
    bool direct(int i, int j, int k, int a, int b, int c) const {
        if (a == b || a == c || b == c) return false;
        Mask seen = stars[i].used | stars[j].used | stars[k].used | bit(a) | bit(b) | bit(c);
        if (!(seen & bit(14))) return false;
        for (const Four& cut : cuts) {
            Frame f = cut.base;
            f.add(a, 48);
            f.add(b, 80);
            f.add(c, 96);
            for (int t = 0; t < 4; ++t) {
                int u = cut.v[t];
                f.add(stars[i].colour[u], bit(t) | 16);
                f.add(stars[j].colour[u], bit(t) | 32);
                f.add(stars[k].colour[u], bit(t) | 64);
            }
            if (!f.misses(cut.roots)) return false;
        }
        return true;
    }

    Word triangles = 0;
    bool triangle(int i, int j, int k, Mask& x, Mask& y, Mask& z) {
        Mask p = x, q = y, r = z;
        bool ok = supported(i,j,k,x,y,z);
        if (++triangles % 65521 == 1) {
            Mask u = 0, v = 0, w = 0;
            for (Mask a = p; a; a &= a - 1)
                for (Mask b = q; b; b &= b - 1)
                    for (Mask c = r; c; c &= c - 1)
                        if (direct(i,j,k,first(a),first(b),first(c))) {
                            u |= a & -a;
                            v |= b & -b;
                            w |= c & -c;
                        }
            assert(ok == bool(u));
            if (ok && collect(p,q,r)) assert(x == u && y == v && z == w);
            if (ok && !collect(p,q,r)) assert(x == p && y == q && z == r);
        }
        return ok;
    }

    // Test the lower bound min(k-2,4) on the number of edges of each
    // colour in the base and k stars. At equality every option is forced.
    using Lists = Mask[8][8];
    Lists lists[9]{};
    int chosen[8]{};

    bool capacity(int k, Lists& m) const {
        Mask one = bit(14) - 1, two = 1, three = 0, four = 0, five = 0;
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
        if ((k == 3 ? one : k == 4 ? two : k == 5 ? three : four) != all) return false;
        Mask tight = all ^ (k == 3 ? two : k == 4 ? three : k == 5 ? four : five);
        Mask forced[8]{};
        int confined[8]{};
        for (int i = 1; i < k; ++i) for (int j = 0; j < i; ++j) {
            Mask& a = m[i][j];
            if (!a) return false;
            if (a & tight) {
                a &= tight;
                if (count(a) > 1) return false;
            }
            if (a <= 3 && (++confined[i] > 2 || ++confined[j] > 2)) return false;
            if (count(a) == 1) {
                if ((forced[i] | forced[j]) & a) return false;
                forced[i] |= a;
                forced[j] |= a;
            }
        }
        for (int i = 1; i < k; ++i) for (int j = 0; j < i; ++j) {
            Mask& a = m[i][j];
            if (count(a) > 1) {
                a &= ~(forced[i] | forced[j]);
                if (!a) return false;
                if (count(a) == 1) {
                    forced[i] |= a;
                    forced[j] |= a;
                }
            }
        }
        return true;
    }

    // Store lists only for pairs containing a carrier (a star using 14).
    std::vector<std::vector<std::uint16_t>> join;
    std::vector<Bits> later;
    Bits candidates[9];
    int carriers = 0;
    struct Cached { int stamp = 0; Mask a = 0, b = 0, c = 0; };
    std::vector<Cached> third;
    int prefix = 0;
    Word visits[9]{};

    bool extend(int k) {
        if (k <= 1) return true;
        int r = k - 1;
        auto& m = lists[k];
        for (int i = 0; i < r; ++i) {
            int a = chosen[i], b = chosen[r];
            m[r][i] = a < carriers ? join[a][b] : options(stars[a], stars[b]);
            if (!m[r][i]) return false;
            for (int j = 0; j < i; ++j) m[i][j] = lists[k-1][i][j];
        }
        if (k == 2) return true;
        const Cached& t = third[chosen[r]];
        bool cached = k > 3 && t.stamp == prefix;
        if (cached) {
            m[1][0] &= t.a;
            m[r][0] &= t.b;
            m[r][1] &= t.c;
        }
        if (!capacity(k, m)) return false;
        for (int i = cached ? 2 : 1; i < r; ++i) for (int j = 0; j < i; ++j) {
            if (!triangle(chosen[r], chosen[i], chosen[j], m[r][i], m[r][j], m[i][j]))
                return false;
        }
        return capacity(k, m);
    }

    // The first four stars must be carriers. For each fixed pair, try
    // third stars in reverse order and cache their triangle restrictions.
    bool possible(int k, int start) {
        if (k == 2) ++prefix;
        int words = int(candidates[k].size());
        int stop = k < 4 ? (carriers + 63)/64 : words;
        for (int offset = 0; offset < stop - start; ++offset) {
            int w = k == 2 ? stop - 1 - offset : start + offset;
            for (Word bits = candidates[k][w]; bits; ) {
                int j = k == 2 ? 63 - std::countl_zero(bits) : first(bits);
                Word vertex = Word(1) << j;
                bits ^= vertex;
                int u = 64*w + j;
                if (k < 4 && u >= carriers) continue;
                if (!k && stars[u].key != stars[u].colour) continue;
                chosen[k] = u;
                if (!extend(k+1)) {
                    if (k == 2) candidates[2][w] ^= vertex;
                    continue;
                }
                ++visits[k+1];
                if (k == 2) {
                    const auto& m = lists[3];
                    third[u] = {prefix, m[1][0], m[2][0], m[2][1]};
                }
                if (k == 7) return true;
                for (int q = w; q < words; ++q)
                    candidates[k+1][q] = u < carriers ? candidates[k][q] & later[u][q]
                                                       : candidates[k][q];
                if (u >= carriers) candidates[k+1][w] &= ~((vertex - 1) | vertex);
                if (possible(k+1, w)) return true;
            }
        }
        return false;
    }

    void check() {
        enumerate({}, core, 0);
        order();
        int n = int(stars.size()), words = (n + 63) / 64;
        for (const Star& s : stars) if (s.carrier()) ++carriers;
        std::cout << "Excluded mask " << (63 ^ roots) << ", stars " << raw
                  << ", retained " << n << ", carriers " << carriers << std::endl;
        for (auto& set : candidates) set.resize(words);
        for (int i = 0; i < n; ++i) candidates[0][i/64] |= Word(1) << (i%64);
        Word pairs = 0;
        for (int i = 0; i < carriers; ++i) {
            join.emplace_back(n);
            later.emplace_back(words);
            for (int j = i+1; j < n; ++j) {
                Mask m = options(stars[i], stars[j]);
                if ((Word(i)*n+j) % 4093 == 0) assert(m == direct(stars[i], stars[j]));
                if (m) {
                    ++pairs;
                    join[i][j] = m;
                    later[i][j/64] |= Word(1) << (j%64);
                }
            }
        }
        std::cout << "Pairs " << pairs << std::endl;
        third.resize(n);
        project();
        assert(!possible(0, 0));
        std::cout << "Prefixes";
        for (int i = 1; i <= 8; ++i) std::cout << " " << visits[i];
        std::cout << "\nTriangle tests " << triangles << std::endl;
    }
};

int main(int argc, char** argv) {
    initCosts();
    assert(argc <= 2);
    int only = argc == 2 ? std::stoi(argv[1]) : 0;
    assert(!only || only == 3 || only == 5 || only == 17 || only == 48);
    for (int mask : {3,5,17,48})
        if (!only || only == mask) Search(mask).check();
}
