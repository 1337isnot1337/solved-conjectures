// Weight eight on seven of ten ordinary vertices.
// The base generator adapts the collision triples of uniform.cpp.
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
#include <iterator>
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
using Base = std::array<int, 21>;
using Cover = std::array<Mask, 8>;

int edge(int i, int j) {
    assert(i != j);
    if (i > j) std::swap(i, j);
    return j * (j - 1) / 2 + i;
}

// Weight of a completed seven-set.
int weight(const Frame& f) {
    int w = 0;
    for (Mask m : f.ends) {
        int t = count(m) / 2;
        w += t * (t - 1) / 2;
    }
    return w;
}

struct Bases {
    int which;
    Seven degree;
    Cover triples{};
    std::vector<Seven> group, stabilizer;
    std::set<Cover> seen;
    std::set<Base> bases;
    int labelled = 0, orbits = 0, presentations = 0;

    Bases(int w, Seven d) : which(w), degree(d) {
        Seven p{0, 1, 2, 3, 4, 5, 6};
        do {
            bool ok = true;
            for (int i = 0; i < 7; ++i) if (d[i] != d[p[i]]) ok = false;
            if (ok) group.push_back(p);
        } while (std::next_permutation(p.begin(), p.end()));
        generate(0, 0);
    }

    // Choose triples by least vertex, then by increasing vertex mask
    // within each group having the same least vertex.
    void generate(int k, Mask low) {
        if (k == which) {
            ++labelled;
            Cover key = triples;
            std::sort(key.begin(), key.end());
            if (seen.count(key)) return;
            ++orbits;
            stabilizer.clear();
            for (const Seven& p : group) {
                Cover image{};
                for (int j = 0; j < k; ++j) for (int i = 0; i < 7; ++i)
                    if (triples[j] & bit(i)) image[j] |= bit(p[i]);
                std::sort(image.begin(), image.end());
                seen.insert(image);
                if (image == key) stabilizer.push_back(p);
            }
            Base row;
            for (int i = 0; i < 21; ++i) row[i] = i;
            paint(0, row, 0);
            return;
        }
        int x = 0;
        while (x < 7 && !degree[x]) ++x;
        assert(x < 7);
        --degree[x];
        for (int y = x + 1; y < 7; ++y) for (int z = y + 1; z < 7; ++z) {
            if (!degree[y] || !degree[z]) continue;
            Mask t = bit(x) | bit(y) | bit(z);
            if (t < low || (k >= 3 && triples[k-3] == t)) continue;
            --degree[y];
            --degree[z];
            triples[k] = t;
            if (*std::max_element(degree.begin(), degree.end()) <= which - k - 1)
                generate(k + 1, degree[x] ? t : 0);
            ++degree[y];
            ++degree[z];
        }
        ++degree[x];
    }

    void paint(int k, const Base& row, int previous) {
        if (k < which) {
            int v[4], n = 0;
            for (int i = 0; i < 7; ++i)
                if (!(triples[k] & bit(i))) v[n++] = i;
            assert(n == 4);
            int low = k && triples[k] == triples[k-1] ? previous + 1 : 1;
            for (int j = low; j <= 3; ++j) {
                int a = row[edge(v[0], v[j])];
                int b = row[edge(v[1 + j % 3], v[1 + (j + 1) % 3])];
                Base next = row;
                std::replace(next.begin(), next.end(), b, a);
                paint(k + 1, next, j);
            }
            return;
        }
        Mask at[21]{};
        int used = 0, weight = 0;
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            Mask& m = at[row[edge(i, j)]];
            if (m & (bit(i) | bit(j))) return;
            if (!m) ++used;
            weight += count(m) / 2;
            m |= bit(i) | bit(j);
        }
        if (weight != which || used > 15) return;
        ++presentations;

        Base best;
        best.fill(21);
        for (const Seven& p : stabilizer) {
            Base names{}, out{};
            int next = 0;
            for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
                int& a = names[row[edge(p[i], p[j])]];
                if (!a) a = ++next;
                out[edge(i, j)] = a - 1;
            }
            best = std::min(best, out);
        }
        bases.insert(best);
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
    bool exceptional = false;
};

struct Stats {
    Word singles = 0, pairs = 0, ordinary = 0, exceptional = 0;
    Word pivots = 0, cliques = 0, pass = 0;
    Word candidates = 0, remaining = 0;
};

// Cache neighbours only for the first chosen pivot.
using List = std::vector<int>;
struct Pool {
    std::vector<Star> stars;
    std::vector<List> neighbours;
};

struct Search {
    Stats& stats;
    int size[15]{}, rem[7]{};
    Mask at[7]{}, bySize[4]{};
    Cut six[7], five[21];
    Frame root;
    Pool pivots, ordinary, exceptional;
    int g[7][7]{};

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
        assert(weight(root) == 8);
        for (int c = 0; c < 15; ++c) bySize[size[c]] |= bit(c);
        for (int i = 0; i < 7; ++i) {
            rem[i] = weight(six[i].frame);
            assert(rem[i] >= 3);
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
        for (int k = 0; k < 21; ++k) {
            const Cut& q = five[k];
            Mask x = a.used ^ bit(a.colour[q.a]) ^ bit(a.colour[q.b]);
            int w = count(q.twice | (q.used & x)) + 2*count(q.twice & x);
            if (w < 3 - a.exceptional) return false;
            a.projection[k] = x;
        }
        for (int t = 0; t < 7; ++t) {
            const Cut& q = six[t];
            Mask x = a.used ^ bit(a.colour[t]);
            // A triple either uses the new centre or lies in the retained six.
            if ((x & q.twice) || rem[t] > count(q.twice)) continue;
            Cost total;
            for (Mask m = q.twice | (x & q.used); m; m &= m-1) {
                int c = first(m);
                Mask v = q.frame.ends[c];
                if (x & bit(c)) v |= bit(t) | bit(a.to[c]);
                total.add(*price[v][q.frame.edge[c]]);
            }
            if (!total.misses(127 ^ (a.exceptional ? bit(t) : 0),zero)) return false;
        }
        return true;
    }

    bool direct(const Star& a) const {
        for (const Cut& q : five) {
            Frame f = q.frame;
            for (int i = 0; i < 7; ++i) if (i != q.a && i != q.b)
                f.add(a.colour[i],bit(q.a) | bit(i));
            if (weight(f) < 3 - a.exceptional) return false;
        }
        for (int t = 0; t < 7; ++t) {
            Frame f = six[t].frame;
            for (int i = 0; i < 7; ++i) if (i != t)
                f.add(a.colour[i],bit(t) | bit(i));
            assert(weight(f) >= 8 - a.exceptional);
            if (!f.misses(127 ^ (a.exceptional ? bit(t) : 0))) return false;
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
                int max = rem[i] + r - 8 + e - count(at[i] & m);
                Mask x = 0;
                for (int t = 0; t <= 3; ++t)
                    if ((!e && r == 8) ? t == max : t <= max) x |= bySize[t];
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
        int target = 8 - a.exceptional - b.exceptional;
        for (int k = 0; k < 21 && keep; ++k) {
            const Cut& cut = five[k];
            Mask x = a.projection[k], y = b.projection[k];
            Mask p = cut.used, q = cut.twice;
            Mask triple = (q & (x | y)) | (p & x & y);
            Mask twice = q | (p & (x | y)) | (x & y);
            int delta = target - count(twice) - 2*count(triple);
            if (delta > 2) return 0;
            if (delta == 2) keep &= q;
            if (delta == 1) keep &= p;
            if (triple || !keep) continue;
            Mask u = bit(cut.a), v = bit(cut.b);
            Mask roots = 127 ^ (a.exceptional ? u : 0) ^ (b.exceptional ? v : 0);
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
                if (weight(h) < 8 - a.exceptional - b.exceptional ||
                        !h.misses(127 ^ (a.exceptional ? u : 0) ^ (b.exceptional ? v : 0)))
                    keep ^= m & -m;
            }
            if (!keep) break;
        }
        return keep;
    }

    bool compatible(const Star& a, const Star& b) {
        for (int i = 0; i < 7; ++i) if (a.colour[i] == b.colour[i]) return false;
        Mask keep = all & ~(a.used | b.used);
        // Lower bounds for the weight of the full nine-set.
        int target = a.exceptional && b.exceptional ? 25 :
                     a.exceptional || b.exceptional ? 28 : 30;
        int fixed = 8 + a.r + b.r + count(a.used & b.used);
        for (Mask m = keep; m; m &= m-1)
            if (fixed + size[first(m)] < target) keep ^= m & -m;
        Mask result = joins(a,b,keep);
        if (++stats.pairs % 262147 == 0) assert(result == direct(a,b,keep));
        return result;
    }

    std::array<int,9> chosen{};

    bool clique(const Pool& pool, int need, const List& ids) {
        for (int i = 0; i + need <= int(ids.size()); ++i) {
            if (need == 1) return true;
            List next;
            for (int j = i+1; j < int(ids.size()); ++j)
                if (compatible(pool.stars[ids[i]],pool.stars[ids[j]]))
                    next.push_back(ids[j]);
            if (clique(pool,need-1,next)) return true;
        }
        return false;
    }

    // Require separate cliques of the two next possible weights.
    bool extend(int k, int need, bool e) {
        if (need <= 0) return true;
        Pool& pool = e ? exceptional : ordinary;
        if (pool.neighbours.empty()) {
            generate(pool,e,e ? 8 : 9);
            pool.neighbours.resize(pivots.stars.size());
            (e ? stats.exceptional : stats.ordinary) += pool.stars.size();
        }
        List& first = pool.neighbours[chosen[0]];
        if (first.empty()) {
            first.push_back(-1);
            for (int i = 0; i < int(pool.stars.size()); ++i)
                if (compatible(pivots.stars[chosen[0]],pool.stars[i])) first.push_back(i);
        }
        List add;
        for (int t : first) if (t >= 0) {
            bool ok = true;
            for (int j = 1; j < k; ++j)
                if (!compatible(pivots.stars[chosen[j]],pool.stars[t])) {
                    ok = false;
                    break;
                }
            if (ok) add.push_back(t);
        }
        return clique(pool,need,add);
    }

    bool check(int k, int e, const List& ids) {
        if (k >= 2) {
            ++stats.cliques;
            if (extend(k,5-2*k+e,false)) {
                ++stats.pass;
                if (extend(k,8-k-e,true)) return true;
            }
        }
        for (int i = 0; i < int(ids.size()); ++i) {
            const Star& x = pivots.stars[ids[i]];
            if (x.exceptional ? e == 6 : k-e == 3) continue;
            chosen[k] = ids[i];
            List next;
            for (int j = i+1; j < int(ids.size()); ++j)
                if (compatible(x,pivots.stars[ids[j]])) next.push_back(ids[j]);
            if (check(k+1,e+x.exceptional,next)) return true;
        }
        return false;
    }

    bool survives() {
        generate(pivots,false,8);
        stats.candidates += pivots.stars.size();
        generate(pivots,true,7);
        stats.pivots += pivots.stars.size();
        List ids;
        for (int i = 0; i < int(pivots.stars.size()); ++i) ids.push_back(i);
        return check(0,0,ids);
    }
};

int main() {
    initCosts();
    for (Seven d : {Seven{6,3,3,3,3,3,3}, Seven{5,4,3,3,3,3,3}, Seven{4,4,4,3,3,3,3}}) {
        Bases data(8,d);
        Stats s;
        int tested = 0;
        for (int i : d) std::cout << i;
        std::cout << " bases " << data.bases.size() << std::endl;
        for (const Base& b : data.bases) {
            Search search(b,s);
            if (!search.root.misses(127)) continue;
            ++tested;
            if (search.survives()) {
                std::cerr << "Survivor " << tested << std::endl;
                ++s.remaining;
            }
        }
        std::cout << "Tested " << tested << " pivots " << s.candidates << " "
                  << s.pivots-s.candidates << " selections " << s.cliques
                  << " ordinary extras " << s.ordinary << " passed " << s.pass
                  << " exceptional extras " << s.exceptional << " survivors "
                  << s.remaining << std::endl;
        if (s.remaining) return EXIT_FAILURE;
    }
}
