// Nine collisions on seven ordinary vertices. See nine.md.
// The direct and packed local split tests are from four.cpp and rootcount.cpp.
// This uses the pivot method of seven8.cpp.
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

using Base = std::array<int, 21>;
using Order = std::array<int, 7>;

int edge(int i, int j) {
    assert(i != j);
    if (i > j) std::swap(i, j);
    return j * (j - 1) / 2 + i;
}

// Compute the weight and the seven deletion weights.
struct Weights {
    int total = 0, after[7]{}, tight = 0;

    explicit Weights(const Frame& f) {
        for (Mask v : f.ends) {
            int t = count(v) / 2;
            if (t < 2) continue;
            total += t * (t - 1) / 2;
            for (; v; v &= v - 1) after[first(v)] -= t - 1;
        }
        for (int& d : after) {
            d += total;
            if (d == 3) ++tight;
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

// A six-set of weight three has one tripled colour or three doubles.
struct Bases {
    std::set<Base> six, seven;
    int labelled = 0, presentations = 0;
    std::vector<Mask> doubles;
    Frame frame;
    int size[15]{}, used = 0;
    Base b{};

    Bases() {
        Mask ends[15]{};
        for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j)
            ends[edge(i,j)] = bit(i) | bit(j);
        for (int i = 0; i < 15; ++i) for (int j = 0; j < i; ++j) {
            if (ends[i] & ends[j]) continue;
            doubles.push_back(bit(i) | bit(j));
            for (int k = 0; k < j; ++k) if (!(ends[k] & (ends[i] | ends[j])))
                record({bit(i) | bit(j) | bit(k),0,0});
        }
        for (Mask x : doubles) for (Mask y : doubles) if (x < y && !(x & y))
            for (Mask z : doubles) if (y < z && !((x | y) & z))
                record({x,y,z});

        for (const Base& row : six) {
            b = row;
            frame = {};
            for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j)
                frame.add(b[edge(i,j)],bit(i) | bit(j));
            used = 0;
            for (int c = 0; c < 15; ++c) {
                size[c] = count(frame.ends[c]) / 2;
                if (size[c]) ++used;
            }
            extend(0,0,0,used);
        }
    }

    void record(const std::array<Mask,3>& repeated) {
        ++labelled;
        Base row{};
        for (int i = 0; i < 15; ++i) row[i] = i;
        for (Mask v : repeated) if (v)
            for (Mask m = v; m; m &= m - 1) row[first(m)] = first(v);
        six.insert(Canonical(row,6,{}).best);
    }

    void extend(int i, Mask seen, int r, int next) {
        if (i < 6) {
            for (int c = 0; c < 15 && c <= next; ++c) {
                if ((seen & bit(c)) || (frame.ends[c] & bit(i)) || r + size[c] > 6)
                    continue;
                b[edge(i,6)] = c;
                extend(i+1,seen | bit(c),r + size[c],next + int(c == next));
            }
            return;
        }
        if (r != 6) return;
        Frame f = frame;
        for (int j = 0; j < 6; ++j) f.add(b[edge(j,6)],bit(j) | 64);
        Weights w(f);
        assert(w.total == 9 && w.tight > 0);
        Order keys{};
        for (int j = 0; j < 7; ++j) {
            if (w.after[j] < 3) return;
            keys[j] = 10 * w.after[j];
            for (Mask m : f.ends)
                if (count(m) == 6 && (m & bit(j))) ++keys[j];
        }
        if (!misses(f,127)) return;
        ++presentations;
        seven.insert(Canonical(b,7,keys).best);
    }
};

struct Star {
    Order colour{};
    Mask used = 0;
    bool exceptional = false;
    int r = 0;
};

struct Totals {
    Word bases = 0, ordinary = 0, exceptional = 0, pairs = 0, triangles[4]{};
    Word extraBases = 0, extra = 0, survivors = 0;
};

using List = std::vector<int>;
using Pool = std::vector<Star>;

struct Search {
    Totals& totals;
    int g[7][7]{}, size[15]{}, d[7]{}, tight = 0;
    Mask at[7]{}, bySize[4]{}, domain[7]{};
    Pool pivots, extra;

    Search(const Base& b, Totals& stats) : totals(stats) {
        Frame f;
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            int c = b[edge(i,j)];
            f.add(c,bit(i) | bit(j));
            g[i][j] = g[j][i] = c;
            ++size[c];
            at[i] |= bit(c);
            at[j] |= bit(c);
        }
        for (int c = 0; c < 15; ++c) bySize[size[c]] |= bit(c);
        Weights w(f);
        assert(w.total == 9 && w.tight > 0);
        tight = w.tight;
        for (int i = 0; i < 7; ++i) d[i] = w.after[i];
    }

    // The base maximizes the number of ordinary six-subsets of weight
    // three. Each such six-set forces the weight of every extension.
    bool allowed(const Frame& f, Mask exceptional) const {
        Weights w(f);
        int e = count(exceptional);
        if (w.total < (e == 0 ? 9 : e == 1 ? 7 : 6)) return false;
        if (!e && w.tight > tight) return false;
        for (int i = 0; i < 7; ++i) {
            if (exceptional & ~bit(i)) {
                if (w.after[i] < 2) return false;
            } else {
                if (w.after[i] < 3) return false;
                if (w.after[i] == 3 && w.total != (e ? 7 : 9)) return false;
            }
        }
        return misses(f,127 ^ exceptional);
    }

    bool single(const Star& a) const {
        for (int i = 0; i < 7; ++i) {
            Frame f;
            for (int j = 0; j < 7; ++j) if (i != j) {
                f.add(a.colour[j],bit(i) | bit(j));
                for (int k = 0; k < j; ++k) if (k != i)
                    f.add(g[j][k],bit(j) | bit(k));
            }
            if (!allowed(f,a.exceptional ? bit(i) : 0)) return false;
        }
        return true;
    }

    void assign(Pool& pool, Star& a, int i, Mask left) {
        if (i == 7) {
            if (single(a)) pool.push_back(a);
            return;
        }
        for (Mask v = domain[i] & left; v; v &= v - 1) {
            a.colour[i] = first(v);
            assign(pool,a,i+1,left ^ bit(first(v)));
        }
    }

    // Use the required replacement weight to restrict each position
    // before assigning the seven colours of the star.
    void generate(Pool& pool, bool exceptional, int r) {
        Star a;
        a.exceptional = exceptional;
        a.r = r;
        for (Mask u = 1; u <= all; ++u) {
            if (count(u) != 7) continue;
            int value = 0;
            for (int t = 1; t <= 3; ++t) value += t * count(u & bySize[t]);
            if (value != r) continue;
            a.used = u;
            Mask available = 0;
            bool possible = true;
            for (int i = 0; i < 7; ++i) {
                int limit = d[i] + r - (exceptional ? 7 : 9) - count(u & at[i]);
                Mask choices = 0;
                for (int t = 0; t <= 3; ++t)
                    if (d[i] == 3 ? t == limit : t <= limit) choices |= bySize[t];
                domain[i] = choices & u & ~at[i];
                if (!domain[i]) {
                    possible = false;
                    break;
                }
                available |= domain[i];
            }
            if (possible && available == u) assign(pool,a,0,u);
        }
    }

    bool compatible(const Star& a, const Star& b) const {
        for (int i = 0; i < 7; ++i) if (a.colour[i] == b.colour[i]) return false;
        Mask keep = all & ~(a.used | b.used);
        int e = a.exceptional + b.exceptional;
        int target = e == 0 ? 33 : e == 1 ? 28 : 25;
        int fixed = 9 + a.r + b.r + count(a.used & b.used);
        for (int t = 0; t <= 3; ++t) if (fixed + t < target) keep &= ~bySize[t];
        if (!keep) return false;

        // A single joining colour must work for all 21 replacements.
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            Frame f;
            for (int v = 0; v < 7; ++v) if (v != i && v != j) {
                f.add(a.colour[v],bit(i) | bit(v));
                f.add(b.colour[v],bit(j) | bit(v));
                for (int u = 0; u < v; ++u) if (u != i && u != j)
                    f.add(g[u][v],bit(u) | bit(v));
            }
            Mask roles = (a.exceptional ? bit(i) : 0) | (b.exceptional ? bit(j) : 0);
            for (Mask v = keep; v; v &= v - 1) {
                Frame test = f;
                test.add(first(v),bit(i) | bit(j));
                if (!allowed(test,roles)) keep ^= v & -v;
            }
            if (!keep) return false;
        }
        return true;
    }

    bool generated = false;

    // A triangle containing an exception either has a fourth compatible
    // pivot or needs an ordinary centre of value ten.
    bool extends(int i, int j, int k) {
        int ordinary = 3 - pivots[i].exceptional - pivots[j].exceptional
                         - pivots[k].exceptional;
        ++totals.triangles[ordinary];
        if (ordinary == 3) return true;
        auto fits = [&](const Star& a) {
            return compatible(pivots[i],a) && compatible(pivots[j],a)
                   && compatible(pivots[k],a);
        };
        if (std::any_of(pivots.begin(),pivots.end(),fits)) return true;
        if (!generated) {
            generate(extra,false,10);
            generated = true;
            ++totals.extraBases;
            totals.extra += extra.size();
        }
        return std::any_of(extra.begin(),extra.end(),fits);
    }

    void run() {
        ++totals.bases;
        generate(pivots,false,9);
        int ordinary = int(pivots.size());
        generate(pivots,true,6);
        int n = int(pivots.size());
        totals.ordinary += ordinary;
        totals.exceptional += n - ordinary;
        std::vector<List> later(n);
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
            if (compatible(pivots[i],pivots[j])) {
                ++totals.pairs;
                later[i].push_back(j);
            }
        for (int i = 0; i < n; ++i) for (int j : later[i]) for (int k : later[j])
            if (std::binary_search(later[i].begin(),later[i].end(),k))
                if (extends(i,j,k)) ++totals.survivors;
    }
};

int main() {
    initCosts();
    Bases data;
    std::cout << "Six-set presentations " << data.labelled
              << " representatives " << data.six.size()
              << " seven-set presentations " << data.presentations
              << " representatives " << data.seven.size() << std::endl;
    Totals totals;
    for (const Base& b : data.seven) Search(b,totals).run();
    std::cout << "Bases " << totals.bases << " ordinary " << totals.ordinary
              << " exceptional " << totals.exceptional << " pairs " << totals.pairs
              << " triangles";
    for (Word n : totals.triangles) std::cout << ' ' << n;
    std::cout << " extra bases " << totals.extraBases << " extra stars " << totals.extra
              << " survivors " << totals.survivors << std::endl;
    assert(totals.survivors == 0);
}
