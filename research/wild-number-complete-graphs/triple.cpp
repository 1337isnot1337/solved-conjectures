// A winning deletion on seven vertices with one triple and four doubles.
// See triple.md. The direct and packed local split tests are adapted from
// ordinary.cpp, four.cpp and rootcount.cpp.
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

using Seven = std::array<int, 7>;
using Pattern = std::array<int, 21>;
using Matching = std::array<Mask, 4>;

int indexOf(int a, int b) {
    if (a > b) std::swap(a,b);
    return b*(b-1)/2+a;
}

// The three edges of colour zero are 01, 23, 45.
// A doubled colour is a mask selecting two of the other eighteen edges.
struct Bases {
    Mask ends[21]{};
    std::vector<Mask> choices;
    std::vector<Pattern> group;
    Matching pairs{};
    std::set<Matching> seen;
    std::vector<Pattern> bases;
    int labelled = 0, retained = 0, cores = 0;

    Bases() {
        Seven p{0,1,2,3,4,5,6};
        do {
            if (p[0]/2 != p[1]/2 || p[2]/2 != p[3]/2 || p[4]/2 != p[5]/2)
                continue;
            Pattern image{};
            for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j)
                image[indexOf(i,j)] = indexOf(p[i],p[j]);
            group.push_back(image);
        } while (std::next_permutation(p.begin(),p.end()));
        assert(group.size() == 48);
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j)
            ends[indexOf(i,j)] = bit(i) | bit(j);
        for (int i = 0; i < 21; ++i) for (int j = 0; j < i; ++j)
            if (!(ends[i] & ends[j])) choices.push_back(bit(i) | bit(j));
        choose(0,0,bit(indexOf(0,1)) | bit(indexOf(2,3)) | bit(indexOf(4,5)));
    }

    void choose(int h, int start, Mask used) {
        if (h < 4) {
            for (int i = start; i < int(choices.size()); ++i) {
                if (choices[i] & used) continue;
                pairs[h] = choices[i];
                choose(h+1,i+1,used | choices[i]);
            }
            return;
        }
        ++labelled;
        int degree[]{2,2,2,2,2,2,0};
        for (Mask m : pairs) for (; m; m &= m-1)
            for (Mask v = ends[first(m)]; v; v &= v-1) ++degree[first(v)];
        int largest = *std::max_element(degree,degree+7);
        if (largest > 5) return;
        ++retained;
        if (largest < 5) return;
        ++cores;
        Matching best;
        best.fill(bit(21));
        for (const Pattern& p : group) {
            Matching image{};
            for (int i = 0; i < 4; ++i) for (Mask m = pairs[i]; m; m &= m-1)
                image[i] |= bit(p[first(m)]);
            std::sort(image.begin(),image.end());
            best = std::min(best,image);
        }
        if (!seen.insert(best).second) return;
        Pattern row{};
        int next = 5, k = 0;
        for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) {
            int c = 0;
            if (i/2 != j/2) {
                for (int t = 0; t < 4; ++t)
                    if (best[t] & bit(indexOf(i,j))) c = t+1;
                if (!c) c = next++;
            }
            row[k++] = c;
        }
        assert(next == 15);
        bases.push_back(row);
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
};

struct Stats {
    Word stars[3]{}, prefixes = 0, pairs = 0, singles = 0;
    Word terminal[9]{}, extraBases = 0, second = 0, survivors = 0;
};

struct Search {
    struct Small { int i, j, k; Mask known; };
    Small small[35];
    Stats& stats;
    int g[7][7]{};
    Frame core;
    Cut six[7], five[21];
    Mask freeAt[7]{};
    std::vector<Star> rows[3];

    Search(const Pattern& d, Stats& out) : stats(out) {
        int next = 0;
        for (int j = 0; j < 7; ++j) for (int i = j+1; i < 7; ++i) {
            Mask e = bit(i) | bit(j);
            int c = d[next++];
            g[i][j] = c;
            core.add(c,e);
            for (int t = 0; t < 7; ++t) if (!(e & bit(t))) six[t].add(c,e);
        }
        assert(next == 21);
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
        k = 0;
        for (int a = 0; a < 7; ++a) for (int b = 0; b < a; ++b) for (int c = 0; c < b; ++c) {
            Mask forbidden = bit(a) | bit(b) | bit(c), base = 0;
            for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j)
                if (!(forbidden & (bit(i) | bit(j)))) base |= bit(g[i][j]);
            small[k++] = {a,b,c,base};
        }
        assert(k == 35);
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
        // Omitting vertex 6 leaves the original triple intact.
        for (int t = 5; t >= 0; --t) {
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

    // r counts a spoke of colour 0 twice and colours 1 to 4 once.
    // Enumerate r <= 1 first. The extra pass uses r = 2 only.
    void enumerate(Star& a, int limit, int i, int r) {
        if (i == 7) {
            if (limit == 1 || r == 2) consider(a,r);
            return;
        }
        Mask possible = freeAt[i] & ~a.used;
        if (r == limit) possible &= ~(bit(5)-1);
        if (r+2 > limit) possible &= ~1u;
        for (; possible; possible &= possible-1) {
            int c = first(possible);
            a.colour[i] = c;
            a.to[c] = i;
            a.used |= bit(c);
            enumerate(a, limit, i+1, r + int(c<5) + int(c==0));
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

        Mask roots = 31;
        Mask result = joins(a,b,keep,roots);
        if (++stats.pairs % 262147 == 0) assert(result == direct(a,b,keep,roots));
        // Every six-set with these centres and four base vertices
        // must contain at most thirteen colours, including the join.
        if (result) for (const auto& f : small) {
            Mask x = a.used ^ bit(a.colour[f.i]) ^ bit(a.colour[f.j]) ^ bit(a.colour[f.k]);
            Mask y = b.used ^ bit(b.colour[f.i]) ^ bit(b.colour[f.j]) ^ bit(b.colour[f.k]);
            Mask known = f.known | x | y;
            if (count(known) > 13) return 0;
            if (count(known) == 13) result &= known;
            if (!result) return 0;
        }
        return result;
    }

    using List = std::vector<const Star*>;
    const Star* chosen[9]{};

    bool extra = false;

    const Star* cached = nullptr;
    List near;

    bool clique(const List& candidates, int need) {
        if (need <= 1) return int(candidates.size()) >= need;
        for (int i = 0; i+need <= int(candidates.size()); ++i) {
            List next;
            for (int j = i+1; j < int(candidates.size()); ++j)
                if (options(*candidates[i],*candidates[j])) next.push_back(candidates[j]);
            if (clique(next,need-1)) return true;
        }
        return false;
    }

    // A selection of all stars having r <= 1 must reach a second
    // weight target together with the stars having r = 2.
    void complete(int k, int weight) {
        ++stats.terminal[k];
        int need = 13 - k - weight;
        if (need <= 0) {
            ++stats.survivors;
            return;
        }
        if (!extra) {
            ++stats.extraBases;
            Star a;
            enumerate(a,2,0,0);
            extra = true;
        }
        if (cached != chosen[0]) {
            cached = chosen[0];
            near.clear();
            for (const auto& a : rows[2])
                if (options(*cached,a)) near.push_back(&a);
        }
        List next;
        for (auto a : near) {
            bool ok = true;
            for (int i = 1; i < k; ++i) if (!options(*chosen[i],*a)) {
                ok = false;
                break;
            }
            if (ok) next.push_back(a);
        }
        if (int(next.size()) < need) return;
        ++stats.second;
        if (clique(next,need)) ++stats.survivors;
    }

    // Try all initial cliques, including supersets past the first target.
    void seek(int k, int weight, const List& candidates) {
        ++stats.prefixes;
        if (weight >= 4) complete(k,weight);
        if (k == 8) return;
        for (int i = 0; i < int(candidates.size()); ++i) {
            const Star& a = *candidates[i];
            chosen[k] = &a;
            List next;
            for (int j = i+1; j < int(candidates.size()); ++j)
                if (options(a,*candidates[j])) next.push_back(candidates[j]);
            seek(k+1,weight+2-a.r,next);
        }
    }

    void run() {
        Star a;
        enumerate(a,1,0,0);
        List low;
        for (int r = 0; r <= 1; ++r) for (const auto& s : rows[r]) low.push_back(&s);
        seek(0,0,low);
    }
};

int main() {
    initCosts();
    Bases data;
    Stats stats;
    for (const Pattern& b : data.bases) Search(b,stats).run();
    std::cout << "Labelled " << data.labelled << " retained " << data.retained
              << " with core " << data.cores << " representatives " << data.bases.size()
              << " stars";
    for (Word n : stats.stars) std::cout << " " << n;
    std::cout << " prefixes " << stats.prefixes << " selections";
    for (int k = 2; k <= 8; ++k) std::cout << " " << stats.terminal[k];
    std::cout << " extra bases " << stats.extraBases << " second " << stats.second
              << " survivors " << stats.survivors << std::endl;
    assert(stats.survivors == 0);
}
