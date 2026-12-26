// Rainbow five-sets in every eleven vertices. See rainbow11.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string_view>
#include <vector>

#ifdef NDEBUG
#error "Run this checker with assertions enabled."
#endif

using Mask = unsigned;
using Triple = std::array<int, 3>;
using Cover = std::vector<Triple>;
using Base = std::array<int, 21>;
using Seven = std::array<int, 7>;
constexpr Mask bit(int i) { return 1u << i; }
constexpr Mask colours = bit(15) - 1;
int edge(int i, int j) {
    assert(i != j);
    if (i > j) std::swap(i, j);
    return j * (j - 1) / 2 + i;
}

// Permute the vertices and name colours in order of first occurrence.
Base canonical(const Base& row) {
    Seven p{0, 1, 2, 3, 4, 5, 6};
    Base best;
    best.fill(21);
    do {
        Base out{}, names{};
        int next = 0;
        for (int j = 1; j < 7; ++j) for (int i = 0; i < j; ++i) {
            int& name = names[row[edge(p[i], p[j])]];
            if (name == 0) name = ++next;
            out[edge(i, j)] = name - 1;
        }
        best = std::min(best, out);
    } while (std::next_permutation(p.begin(), p.end()));
    return best;
}

struct Bases {
    int accepted = 0;
    std::set<Base> distinct;

    // Each triple leaves four points. Pick one of their three matchings
    // and identify its two edges. The only repeated triple is at 0 and 1.
    void visit(const Cover& cover, int k, Base row, int previous = 0) {
        if (k < int(cover.size())) {
            Triple t = cover[k];
            int v[4], n = 0;
            for (int i = 0; i < 7; ++i)
                if (i != t[0] && i != t[1] && i != t[2]) v[n++] = i;
            assert(n == 4);
            for (int r = 1; r <= 3; ++r) {
                if (k == 1 && t == cover[0] && r <= previous) continue;
                int a = row[edge(v[0], v[r])];
                int b = row[edge(v[1 + r % 3], v[1 + (r + 1) % 3])];
                Base next = row;
                std::replace(next.begin(), next.end(), b, a);
                visit(cover, k + 1, next, r);
            }
            return;
        }
        Mask endpoints[21]{};
        int used = 0, weight = 0;
        for (int j = 1; j < 7; ++j) for (int i = 0; i < j; ++i) {
            Mask& m = endpoints[row[edge(i, j)]];
            if (m & (bit(i) | bit(j))) return;
            if (!m) ++used;
            weight += std::popcount(m) / 2;
            m |= bit(i) | bit(j);
        }
        if (used > 15 || weight != k) return;
        ++accepted;
        distinct.insert(canonical(row));
    }
};

struct Star {
    Seven spoke{};
    Mask used = 0;
    std::array<Mask, 35> onTriple{};
};

struct Totals {
    std::uint64_t stars = 0, pairs = 0, triangles = 0, fours = 0;
};

struct Search {
    Totals& total;
    Mask at[7]{};
    std::array<Triple, 35> triple{};
    std::array<Mask, 35> triangleColours{};
    struct Four {
        int a, b, c, d;
        Mask mask;
    };
    std::vector<Four> rainbow;
    std::vector<Star> stars;

    Search(const Base& base, Totals& t) : total(t) {
        int k = 0;
        for (int i = 0; i < 7; ++i) for (int j = i + 1; j < 7; ++j) {
            at[i] |= bit(base[edge(i, j)]);
            at[j] |= bit(base[edge(i, j)]);
            for (int l = j + 1; l < 7; ++l) {
                Mask m = bit(base[edge(i, j)]) | bit(base[edge(i, l)]) | bit(base[edge(j, l)]);
                triple[k] = {i, j, l};
                triangleColours[k++] = m;
                for (int h = l + 1; h < 7; ++h) {
                    Mask q = m | bit(base[edge(i, h)]) | bit(base[edge(j, h)]) | bit(base[edge(l, h)]);
                    if (std::popcount(q) == 6) rainbow.push_back({i, j, l, h, q});
                }
            }
        }
        assert(k == 35);
    }

    void enumerate(Star& s, int i, Mask used) {
        if (i < 7) {
            for (Mask a = colours & ~(used | at[i]); a; a &= a - 1) {
                int c = std::countr_zero(a);
                s.spoke[i] = c;
                enumerate(s, i + 1, used | bit(c));
            }
            return;
        }
        const Seven& x = s.spoke;
        for (auto [a, b, c, d, m] : rainbow)
            if (!(m & (bit(x[a]) | bit(x[b]) | bit(x[c]) | bit(x[d])))) return;
        s.used = used;
        for (int j = 0; j < 35; ++j) {
            auto [a, b, c] = triple[j];
            s.onTriple[j] = bit(x[a]) | bit(x[b]) | bit(x[c]);
        }
        stars.push_back(s);
    }

    bool compatible(const Star& a, const Star& b) const {
        for (int i = 0; i < 7; ++i) if (a.spoke[i] == b.spoke[i]) return false;
        Mask joins = colours & ~(a.used | b.used);
        for (int i = 0; i < 35; ++i) {
            Mask seen = triangleColours[i] | a.onTriple[i] | b.onTriple[i];
            if (std::popcount(seen) == 9) joins &= seen;
            if (!joins) return false;
        }
        return true;
    }

    void run() {
        Star a;
        enumerate(a, 0, 0);
        int n = int(stars.size());
        total.stars += n;
        std::vector<std::vector<int>> later(n);
        for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j)
            if (compatible(stars[i], stars[j])) {
                later[i].push_back(j);
                ++total.pairs;
            }
        auto adjacent = [&](int i, int j) {
            return std::binary_search(later[i].begin(), later[i].end(), j);
        };
        for (int i = 0; i < n; ++i) for (int j : later[i]) for (int k : later[j])
            if (adjacent(i, k)) {
                ++total.triangles;
                for (int l : later[k]) if (adjacent(i, l) && adjacent(j, l)) ++total.fours;
            }
    }
};

void check(const Cover& cover) {
    Bases bases;
    Base row;
    for (int i = 0; i < 21; ++i) row[i] = i;
    bases.visit(cover, 0, row);
    Totals t;
    for (const Base& b : bases.distinct) Search(b, t).run();
    std::cout << bases.accepted << " " << bases.distinct.size() << " " << t.stars << " "
              << t.pairs << " " << t.triangles << " " << t.fours << std::endl;
    assert(t.fours == 0);
}

// Consecutive pairs in each string give a perfect matching.
void example() {
    constexpr std::array<std::string_view, 15> matchings{
        "0713245689aebcdf",
        "0126384957adbecf",
        "0415283769acbfde",
        "0819273645afbdce",
        "061a2b345879cdef",
        "0c123e475d689fab",
        "021c354d6b7f8e9a",
        "031b2c4a596e7d8f",
        "051d293c4f6a7e8b",
        "0a142f3b5c6d789e",
        "0b162a3f485e7c9d",
        "091e234c5b6f7a8d",
        "0d1f25394e6c7b8a",
        "0e172d3a465f8c9b",
        "0f182e3d4b5a679c",
    };
    Mask g[16][16]{};
    for (int c = 0; c < 15; ++c) {
        Mask seen = 0;
        assert(matchings[c].size() == 16);
        for (int i = 0; i < 16; i += 2) {
            constexpr std::string_view labels = "0123456789abcdef";
            auto a = labels.find(matchings[c][i]), b = labels.find(matchings[c][i + 1]);
            assert(a < 16 && b < 16 && a != b && !g[a][b]);
            g[a][b] = g[b][a] = bit(c);
            seen |= bit(a) | bit(b);
        }
        assert(seen == bit(16) - 1);
    }
    int hist[11]{};
    for (Mask s = 0; s < bit(10); ++s) if (std::popcount(s) == 5) {
        Mask m = 0;
        for (int i = 0; i < 10; ++i) if (s & bit(i))
            for (int j = 0; j < i; ++j) if (s & bit(j)) m |= g[i][j];
        ++hist[std::popcount(m)];
    }
    std::cout << "Example, 5 to 10 colours";
    for (int i = 5; i <= 10; ++i) std::cout << " " << hist[i];
    std::cout << std::endl;
    assert(hist[10] == 0);
}

int main() {
    Cover fano{{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}};
    std::cout << "Presentations Bases Stars Pairs Triangles Fours\n";
    check(fano);
    fano.insert(fano.begin(), Triple{0,1,2});
    check(fano);
    check({{0,1,2}, {0,1,3}, {0,2,4}, {1,2,5}, {0,5,6}, {1,4,6}, {2,3,6}, {3,4,5}});
    example();
}
