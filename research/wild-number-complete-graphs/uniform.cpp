// A seven-set with three collisions in every six-subset. See uniform.md.
// The direct legal-split scorer is adapted from four.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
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
        Mask twice = 0;
        for (int c = 0; c < 15; ++c) {
            if (count(ends[c]) == 6) return true;
            if (count(ends[c]) == 4) {
                ++n;
                twice |= bit(c);
            }
        }
        for (Mask u = roots; u; u &= u - 1) {
            Mask z = u & -u, six = 127 ^ z;
            int narrow = 0;
            for (Mask a = six; a; a = (a - 1) & six) {
                Mask b = six ^ a;
                if (a > b || count(a) != 3) continue;
                bool legal = true;
                int h = 0, j = 0, w = 0;
                for (Mask v = twice; v; v &= v - 1) {
                    int c = first(v);
                    Mask m = ends[c];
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

using Seven = std::array<int, 7>;
using Base = std::array<int, 21>;
using Cover = std::array<Mask, 7>;

int edge(int i, int j) {
    assert(i != j);
    if (i > j) std::swap(i, j);
    return j * (j - 1) / 2 + i;
}

// New centres are never tested as candidate roots.
bool allowed(const Frame& f, Mask ignored) {
    int degree[7]{}, w = 0;
    for (Mask m : f.ends) {
        int t = count(m) / 2;
        if (t < 2) continue;
        w += t * (t - 1) / 2;
        for (; m; m &= m - 1) degree[first(m)] += t - 1;
    }
    for (int i = 0; i < 7; ++i)
        if (w - degree[i] < ((ignored & ~bit(i)) ? 2 : 3)) return false;
    return f.misses(127 ^ ignored);
}

struct Bases {
    Seven degree{3,3,3,3,3,3,3};
    Cover triples{};
    std::vector<Seven> group, stabilizer;
    std::set<Cover> seen;
    std::set<Base> bases;
    int labelled = 0, orbits = 0, presentations = 0;

    Bases() {
        Seven p{0, 1, 2, 3, 4, 5, 6};
        do {
            group.push_back(p);
        } while (std::next_permutation(p.begin(), p.end()));
        generate(0, 0);
    }

    // Choose triples by least vertex, then by increasing vertex mask
    // within each group having the same least vertex.
    void generate(int k, Mask low) {
        if (k == 7) {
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
        assert(0 <= k && k < 7);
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
            if (*std::max_element(degree.begin(), degree.end()) <= 7 - k - 1)
                generate(k + 1, degree[x] ? t : 0);
            ++degree[y];
            ++degree[z];
        }
        ++degree[x];
    }

    void paint(int k, const Base& row, int previous) {
        if (k < 7) {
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
        if (weight != 7 || used > 15) return;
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

struct Stats {
    Word tested = 0, stars = 0, pairs = 0, selections = 0;
    Word extraBases = 0, extraStars = 0, survivors = 0;
};

struct Star {
    Seven spoke{};
    Mask used = 0;
    int r = 0;
};

struct Search {
    const Base& b;
    Stats& stats;
    Mask at[7]{};
    int size[15]{}, remaining[7]{};
    Frame full, six[7];
    std::vector<Star> stars, extra;
    bool ready = false;
    std::vector<std::vector<int>> later;

    Search(const Base& row, Stats& s) : b(row), stats(s) {
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            int c = b[edge(i, j)];
            ++size[c];
            at[i] |= bit(c);
            at[j] |= bit(c);
            Mask m = bit(i) | bit(j);
            full.add(c, m);
            for (int k = 0; k < 7; ++k) if (!(m & bit(k))) six[k].add(c, m);
        }
        for (int i = 0; i < 7; ++i) {
            remaining[i] = 7;
            for (int j = 0; j < 7; ++j) if (j != i)
                remaining[i] -= size[b[edge(i, j)]] - 1;
            assert(remaining[i] == 3);
        }
    }

    bool single(const Star& a) const {
        for (int i = 0; i < 7; ++i) {
            Frame f = six[i];
            for (int j = 0; j < 7; ++j) if (j != i)
                f.add(a.spoke[j], bit(i) | bit(j));
            if (!allowed(f, bit(i))) return false;
        }
        return true;
    }

    // Use r <= 8 first, then r = 9 only if necessary.
    void light(Star& a, int i, int limit) {
        if (i == 7) {
            if ((limit == 8 || a.r == 9) && single(a))
                (limit == 8 ? stars : extra).push_back(a);
            return;
        }
        for (Mask m = all & ~(at[i] | a.used); m; m &= m - 1) {
            int c = first(m);
            if (a.r + size[c] > limit) continue;
            a.spoke[i] = c;
            a.r += size[c];
            a.used |= bit(c);
            light(a, i + 1, limit);
            a.used ^= bit(c);
            a.r -= size[c];
        }
    }

    // Substitute the two centres for i and j. The edge joining them
    // must have a single colour that works on every replacement.
    Mask joins(const Star& a, const Star& d) const {
        for (int i = 0; i < 7; ++i) if (a.spoke[i] == d.spoke[i]) return 0;
        Mask keep = all & ~(a.used | d.used);
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            Mask m = bit(i) | bit(j);
            Frame f;
            for (int r = 0; r < 7; ++r) if (!(m & bit(r))) {
                f.add(a.spoke[r], bit(i) | bit(r));
                f.add(d.spoke[r], bit(j) | bit(r));
                for (int t = 0; t < r; ++t) if (!(m & bit(t)))
                    f.add(b[edge(r, t)], bit(r) | bit(t));
            }
            for (Mask v = keep; v; v &= v - 1) {
                Frame g = f;
                g.add(first(v), m);
                if (!allowed(g, m)) keep ^= v & -v;
            }
            if (!keep) return 0;
        }
        return keep;
    }

    // Try every clique among the stars of positive 9-r.
    // An actual clique of all such stars must also pass extend().
    std::vector<int> chosen;

    bool extend(int weight) {
        if (weight + int(chosen.size()) >= 13) return true;
        if (!ready) {
            Star a;
            light(a, 0, 9);
            ready = true;
            ++stats.extraBases;
            stats.extraStars += extra.size();
        }
        for (const Star& a : extra) {
            bool ok = true;
            for (int i : chosen) if (!joins(a, stars[i])) {
                ok = false;
                break;
            }
            if (ok) return true;
        }
        return false;
    }

    void cliques(const std::vector<int>& candidates, int weight) {
        if (weight >= 4) {
            ++stats.selections;
            if (extend(weight)) ++stats.survivors;
        }
        if (chosen.size() == 9) return;
        for (auto i = candidates.begin(); i != candidates.end(); ++i) {
            std::vector<int> next;
            const auto& links = later[*i];
            std::set_intersection(i+1, candidates.end(), links.begin(), links.end(),
                                  std::back_inserter(next));
            chosen.push_back(*i);
            cliques(next, weight + 9 - stars[*i].r);
            chosen.pop_back();
        }
    }

    void run() {
        if (!allowed(full, 0)) return;
        ++stats.tested;
        Star a;
        light(a, 0, 8);
        int n = int(stars.size());
        stats.stars += n;
        later.resize(n);
        std::vector<int> ids;
        for (int i = 0; i < n; ++i) {
            ids.push_back(i);
            for (int j = i + 1; j < n; ++j) {
                Mask m = joins(stars[i], stars[j]);
                if (!m) continue;
                ++stats.pairs;
                later[i].push_back(j);
            }
        }
        cliques(ids, 0);
    }
};

int main() {
    Bases data;
    Stats stats;
    for (const Base& row : data.bases) Search(row, stats).run();
    std::cout << "Labelled Orbits Presentations Bases Tested Stars Pairs Selections"
                 " ExtraBases ExtraStars Survivors\n";
    std::cout << data.labelled << " " << data.orbits << " " << data.presentations
              << " " << data.bases.size() << " " << stats.tested << " " << stats.stars
              << " " << stats.pairs << " " << stats.selections << " " << stats.extraBases
              << " " << stats.extraStars << " " << stats.survivors << std::endl;
    assert(stats.survivors == 0);
}
