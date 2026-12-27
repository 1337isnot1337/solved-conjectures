// Exterior-star test for seven prescribed vertices of weights 10 through 20.
// See ten-stars.md for the reductions and the two deficit inequalities.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <string_view>

namespace {
using Mask = unsigned;
constexpr Mask bit(int i) { return 1u << i; }
int first(Mask m) { return std::countr_zero(m); }
int count(Mask m) { return std::popcount(m); }
constexpr Mask vertices = bit(7)-1, colours = bit(15)-1, edges = bit(21)-1;
constexpr int id(int i, int j) { return i*(i-1)/2 + j; } // i > j

bool lowCase;

struct Stats {
    long long labelled = 0, eligible = 0, bases = 0, stars = 0;
    long long tested = 0, compatible = 0, retry = 0, extra = 0, survivors = 0;
} stats[21];

// A mask for each matching and for the omitted pairs leaving two edges of it.
Mask pairMask[21];
struct Matching { Mask used, retained; };
std::vector<Matching> triples, doubles;
using Base = std::array<Mask,10>;

Matching matching(Mask used) {
    Mask retained = 0;
    for (int q = 0; q < 21; ++q) {
        int left = 0;
        for (Mask m = used; m; m &= m-1)
            if (!(pairMask[first(m)] & pairMask[q])) ++left;
        if (left >= 2) retained |= bit(q);
    }
    return {used, retained};
}

struct Permutation {
    Mask to[21];
    Mask image(Mask m) const {
        Mask out = 0;
        for (; m; m &= m-1) out |= to[first(m)];
        return out;
    }
};
std::vector<Permutation> permutations;

void setup() {
    for (int i = 1; i < 7; ++i) for (int j = 0; j < i; ++j)
        pairMask[id(i,j)] = bit(i) | bit(j);
    for (int i = 0; i < 21; ++i) for (int j = 0; j < i; ++j) {
        if (pairMask[i] & pairMask[j]) continue;
        doubles.push_back(matching(bit(i) | bit(j)));
        for (int k = 0; k < j; ++k)
            if (!((pairMask[i] | pairMask[j]) & pairMask[k]))
                triples.push_back(matching(bit(i) | bit(j) | bit(k)));
    }
    // The nested loops already put each list in increasing mask order.
    std::array<int,7> p{0,1,2,3,4,5,6};
    do {
        Permutation m;
        for (int i = 1; i < 7; ++i) for (int j = 0; j < i; ++j)
            m.to[id(i,j)] = bit(id(std::max(p[i],p[j]), std::min(p[i],p[j])));
        permutations.push_back(m);
    } while (std::next_permutation(p.begin(), p.end()));
}

// For the local tests it suffices to know the endpoints of each colour.
// Every seven-set on which misses() is called has weight at least seven.
struct Frame {
    Mask ends[15]{};
    void add(int c, Mask edge) {
        if (ends[c] & edge) throw std::logic_error("improper colour");
        ends[c] |= edge;
    }
    int frequency(int c) const { return count(ends[c])/2; }
    int weight() const {
        int w = 0;
        for (int c = 0; c < 15; ++c) {
            int t = frequency(c);
            w += t*(t-1)/2;
        }
        return w;
    }
    bool misses(Mask roots) const {
        Mask doubled[10];
        int n = 0;
        for (Mask m : ends) {
            if (count(m) == 6) return true;
            if (count(m) == 4) doubled[n++] = m;
        }
        if (n < 7) throw std::logic_error("weight below seven");
        for (; roots; roots &= roots-1) {
            Mask z = roots & -roots, six = vertices ^ z;
            for (Mask a = six; a; a = (a-1) & six) {
                Mask b = six ^ a;
                if (a > b || count(a) != 3) continue;
                int h = 0, j = 0;
                bool legal = true;
                for (int i = 0; i < n; ++i) {
                    Mask m = doubled[i];
                    if (m & z) {
                        ++h;
                        if ((m ^ z) == a || (m ^ z) == b) legal = false;
                    } else if (count(m & a) == 2) ++j;
                }
                if (legal && (n-h-j >= 4 || (h == 4 && j == 0))) return false;
            }
        }
        return true;
    }
};

struct Star {
    std::array<int,7> spoke{};
    Mask used = 0;
    int increment = 0, partial[21]{}, full[7]{};
    Mask restricted(int i, int j) const {
        return used ^ bit(spoke[i]) ^ bit(spoke[j]);
    }
};

struct Search {
    int D, present = 0;
    Stats& tally;
    int t[15]{};
    Mask at[7]{};
    Frame six[7], five[21];
    Mask seen[21]{}, twice[21]{};
    int weight[21]{}, d[7]{};
    std::vector<Star> stars;
    std::vector<std::vector<signed char>> cache;

    Search(int w, const Base& base) : D(w), tally(stats[w]) {
        Mask rest = edges;
        auto add = [&](Mask m) {
            int c = present++;
            t[c] = count(m);
            rest ^= m;
            for (; m; m &= m-1) {
                Mask edge = pairMask[first(m)];
                for (int i = 0; i < 7; ++i) {
                    if (edge & bit(i)) at[i] |= bit(c);
                    else six[i].add(c, edge);
                }
                for (int q = 0; q < 21; ++q)
                    if (!(edge & pairMask[q])) five[q].add(c, edge);
            }
        };
        for (Mask m : base) if (m) add(m);
        while (rest) add(rest & -rest);
        for (int i = 0; i < 7; ++i) d[i] = six[i].weight();
        for (int q = 0; q < 21; ++q) {
            weight[q] = five[q].weight();
            for (int c = 0; c < present; ++c) {
                if (five[q].frequency(c) > 0) seen[q] |= bit(c);
                if (five[q].frequency(c) == 2) twice[q] |= bit(c);
            }
            if (weight[q] < (lowCase ? 1 : 2)) throw std::logic_error("bad ordinary five");
        }
    }

    // The chosen seven-colour set fixes the increment. Give names to
    // absent colours in order of their first appearance.
    Mask options[7]{};
    void assign(Star& s, int i, Mask unused, int fresh) {
        if (i == 7) {
            for (int j = 0; j < 7; ++j) {
                // The vacated position j represents the exterior centre.
                Frame f = six[j];
                for (int k = 0; k < 7; ++k)
                    if (k != j) f.add(s.spoke[k], bit(j) | bit(k));
                if (s.full[j] != f.weight()) throw std::logic_error("replacement weight");
                if (!f.misses(vertices ^ bit(j))) return;
            }
            if (s.increment == 0) throw std::logic_error("repeated star possible");
            stars.push_back(s);
            return;
        }
        for (Mask m = unused & options[i] & (bit(fresh+1)-1); m; m &= m-1) {
            int c = first(m);
            s.spoke[i] = c;
            s.full[i] = d[i] + s.increment - t[c] - count(s.used & at[i]);
            // Each determined pair of omitted positions gives a mixed
            // six-set even before the other spoke positions are assigned.
            bool ok = true;
            for (int j = 0; j < i && ok; ++j) {
                int q = id(i,j);
                Mask x = s.restricted(i,j);
                int z = s.partial[q] = weight[q] + count(x & seen[q]) + count(x & twice[q]);
                if (weight[q] == 1 && (z < 3 || z+d[i]+d[j] > 13)) ok = false;
                if (z == 2 && (s.full[i] != 8 || s.full[j] != 8)) ok = false;
            }
            if (ok) assign(s, i+1, unused ^ bit(c), fresh + (c == fresh));
        }
    }

    void generate(int threshold, Mask set = 0, int r = 0, int next = 0) {
        if (r >= threshold) return;
        if (count(set) < 7) {
            int fresh = present + count(set >> present);
            for (int c = next; c < 15 && c <= fresh; ++c)
                generate(threshold, set | bit(c), r+t[c], c+1);
            return;
        }
        if (3*D + 4*r < 56) return;
        for (int i = 0; i < 7; ++i) {
            int upper = d[i] + r - count(set & at[i]);
            if (upper < 8) return;
            options[i] = 0;
            for (Mask m = set & ~at[i]; m; m &= m-1) {
                int c = first(m);
                int w = upper - t[c];
                if (8 <= w && w <= 6*d[i]-4-D) options[i] |= bit(c);
            }
            if (!options[i]) return;
        }
        Star s;
        s.used = set;
        s.increment = r;
        assign(s, 0, set, present);
    }

    bool joins(const Star& u, const Star& v) const {
        int common = count(u.used & v.used);
        int fixed = 3*D + 6*(u.increment + v.increment) + 10*common;
        for (Mask m = colours & ~(u.used | v.used); m; m &= m-1) {
            int c = first(m);
            if (fixed + 10*t[c] < 21*7) continue;
            bool ok = true;
            for (int i = 1; i < 7 && ok; ++i) for (int j = 0; j < i; ++j) {
                int q = id(i,j);
                int w = u.partial[q] + v.partial[q] - weight[q]
                    + count(u.restricted(i,j) & v.restricted(i,j)) + five[q].frequency(c);
                if (w < 7 || (w != 7 && (u.partial[q] == 2 || v.partial[q] == 2))) {
                    ok = false;
                    break;
                }
            }
            for (int i = 1; i < 7 && ok; ++i) for (int j = 0; j < i; ++j) {
                Frame f = five[id(i,j)];
                f.add(c, bit(i) | bit(j));
                for (int k = 0; k < 7; ++k) if (k != i && k != j) {
                    f.add(u.spoke[k], bit(i) | bit(k));
                    f.add(v.spoke[k], bit(j) | bit(k));
                }
                if (!f.misses(vertices ^ bit(i) ^ bit(j))) { ok = false; break; }
            }
            if (ok) return true;
            if (c >= present) break; // All remaining unused absent colours are equivalent.
        }
        return false;
    }

    // The names absent from O and not yet used on either row are interchangeable.
    bool align(const Star& u, Star& v, int i, int fresh) const {
        while (i < 7 && v.spoke[i] < present) ++i;
        if (i == 7) return joins(u,v);
        for (int c = present; c < 15 && c <= fresh; ++c) {
            if ((v.used & bit(c)) || c == u.spoke[i]) continue;
            v.spoke[i] = c;
            v.used |= bit(c);
            if (align(u, v, i+1, fresh + (c == fresh))) return true;
            v.used ^= bit(c);
        }
        return false;
    }

    bool compatible(const Star& u, Star v) const {
        for (int i = 0; i < 7; ++i)
            if (v.spoke[i] < present && u.spoke[i] == v.spoke[i]) return false;
        for (int i = 0; i < 7; ++i) {
            if (u.full[i] + v.full[i] + D > 6*d[i]+4) return false;
            for (int j = 0; j < i; ++j) {
                int q = id(i,j);
                if (weight[q] == 1 && u.partial[q]+v.partial[q]+d[i]+d[j] > 16)
                    return false;
            }
        }
        v.used &= bit(present)-1;
        return align(u, v, 0, present + count(u.used >> present));
    }

    // Increasing cliques. The first target uses the threshold b and the
    // optional second target uses b+1, one more unit per selected row.
    bool select(const std::vector<int>& candidates, int b, int low, int high) {
        int total = 0;
        for (int i : candidates) total += b - stars[i].increment;
        int n = int(candidates.size());
        for (int p = 0; p < n; ++p) {
            if (total < low || total + n-p < high) break;
            int i = candidates[p], gain = b - stars[i].increment;
            if (gain >= low && gain+1 >= high) return true;
            std::vector<int> next;
            for (int q = p+1; q < n; ++q) {
                int j = candidates[q];
                if (gain < low && next.empty() && stars[j].increment == b) break;
                auto& entry = cache[i][j];
                if (entry < 0) {
                    entry = compatible(stars[i], stars[j]);
                    ++tally.tested;
                    tally.compatible += entry;
                }
                if (entry) next.push_back(j);
            }
            if (select(next, b, low-gain, high-gain-1)) return true;
            total -= gain;
        }
        return false;
    }

    bool survives(int extra) {
        int sum = 105-4*D, b = sum/9+1;
        stars.clear();
        generate(b+extra);
        (extra ? tally.extra : tally.stars) += stars.size();
        std::sort(stars.begin(), stars.end(), [](const Star& u, const Star& v) {
            return u.increment == v.increment ? u.spoke < v.spoke : u.increment < v.increment;
        });
        cache.assign(stars.size(), std::vector<signed char>(stars.size(), -1));
        std::vector<int> ids(stars.size());
        std::iota(ids.begin(), ids.end(), 0);
        return select(ids, b, 9*b-sum, extra ? 9*(b+1)-sum : 0);
    }
};

struct Generate {
    Base base{};
    int c, m, D;
    explicit Generate(int n3, int n2) : c(n3), m(n3+n2), D(3*n3+n2) {
        if (!c) {
            pairEdges(0, bit(20)-1, 0, 0);
            return;
        }
        Matching a = triples.front();
        base[0] = a.used;
        extend(1, 1, a.used, a.retained, 0);
    }

    // If no colour triples, D=10 leaves a single edge of multiplicity
    // one. Fix it at the final index and pair the other twenty edges.
    void pairEdges(int i, Mask left, Mask one, Mask two) {
        if (!left) {
            Frame f;
            for (int j = 0; j < i; ++j)
                for (Mask s = base[j]; s; s &= s-1) f.add(j, pairMask[first(s)]);
            if (f.misses(vertices)) extend(i, 0, edges ^ bit(20), one, two);
            return;
        }
        int x = first(left);
        left ^= bit(x);
        for (Mask rest = left; rest; rest &= rest-1) {
            int y = first(rest);
            if (pairMask[x] & pairMask[y]) continue;
            Matching a = matching(bit(x) | bit(y));
            base[i] = a.used;
            pairEdges(i+1, left ^ bit(y), one | a.retained, two | (one & a.retained));
        }
    }

    bool canonical(int length) const {
        for (const auto& p : permutations) {
            bool normalized = !c && p.image(bit(20)) == bit(20);
            for (int i = 0; i < c; ++i)
                if (p.image(base[i]) == base[0]) { normalized = true; break; }
            if (!normalized) continue;
            Base z{};
            for (int i = 0; i < length; ++i) {
                z[i] = p.image(base[i]);
                int start = i < c ? 0 : c;
                for (int j = i; j > start && key(z[j]) < key(z[j-1]); --j)
                    std::swap(z[j], z[j-1]);
            }
            for (int i = 0; i < length; ++i) {
                if (key(z[i]) < key(base[i])) return false;
                if (key(z[i]) > key(base[i])) break;
            }
        }
        return true;
    }

    Mask key(Mask z) const { return c ? z : (Mask(first(z)) << 21) | z; }

    // one and two record omitted pairs witnessing at least one or two
    // internal doubled colours among the five remaining vertices.
    void extend(int i, int start, Mask used, Mask one, Mask two) {
        if (i == m) {
            auto& row = stats[D];
            ++row.labelled;
            if (one != edges || ((two != edges) != lowCase)) return;
            ++row.eligible;
            if (!canonical(m)) return;
            Search search(D,base);
            for (int d : search.d) if (6*d < D+12) return;
            ++row.bases;
            if (search.survives(0)) {
                ++row.retry;
                if (search.survives(1)) ++row.survivors;
            }
            return;
        }
        const auto& list = i < c ? triples : doubles;
        if (i == c) {
            if (!canonical(c)) return;
            start = 0;
        }
        for (int j = start; j < int(list.size()); ++j) {
            Matching a = list[j];
            if (used & a.used) continue;
            base[i] = a.used;
            extend(i+1, j+1, used | a.used, one | a.retained, two | (one & a.retained));
        }
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    lowCase = std::string_view(argv[1]) == "low";
    if (!lowCase && std::string_view(argv[1]) != "high") return 2;
    setup();
    std::cout << "D labelled eligible bases stars retry extra tested compatible survivors\n";
    bool failed = false;
    for (int d = lowCase ? 10 : 14; d < 21; ++d) {
        for (int c = 0; 3*c <= d; ++c) {
            int n = d-3*c;
            if (3*c + 2*n <= 21 && 21-2*c-n <= 15) Generate(c,n);
        }
        const auto& a = stats[d];
        std::cout << d << ' ' << a.labelled << ' ' << a.eligible << ' ' << a.bases << ' '
            << a.stars << ' ' << a.retry << ' ' << a.extra << ' ' << a.tested << ' '
            << a.compatible << ' ' << a.survivors << std::endl;
        if (a.survivors) failed = true;
    }
    return failed ? 1 : 0;
}
