// Prescribed-root score 42 for each rainbow six-set, keeping at least
// four ordinary vertices. See pivot42.md. The star and pair tests adapt
// exchanges43.cpp and the rooted searches of Krystian Boruszewski.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "This checker requires assertions."
#endif

using Mask = unsigned;
using Word = std::uint64_t;
using Ends = std::array<std::uint8_t, 15>;  // matching endpoints by colour
using Star = std::array<int, 6>;            // star colours by old vertex
using Bits = std::vector<Word>;
using Active = std::vector<std::pair<int, Word>>;  // nonempty words

constexpr Mask bit(int i) { return 1u << i; }
constexpr Mask all = bit(15) - 1;

// Bits 0..5 are old, 6 and 7 are new. For a single star omit bit 7.
// A double touching 0 forbids the split containing its three other points.
bool misses(const Ends& ends, int omit, int limit = 42) {
    // At most six root edges and fifteen ordinary edges are available.
    Mask root[6], other[7];
    int h = 0, d = 0;
    for (Mask m : ends) {
        int n = std::popcount(m);
        if (n == 6) return true;
        if (n != 4) continue;
        if (m & 1) root[h++] = m ^ 1;
        else other[d++] = m;
    }
    Mask six = 254 ^ bit(omit);
    for (Mask a = six; a; a = (a - 1) & six) {
        Mask b = six ^ a;
        if (a > b || std::popcount(a) != 3) continue;
        bool legal = true;
        for (int i = 0; i < h; ++i)
            if (a == root[i] || b == root[i]) legal = false;
        if (!legal) continue;
        int score = 36 + h;
        for (int i = 0; i < d; ++i)
            if (std::popcount(a & other[i]) == 2) score += 3;
        if (score <= limit) return false;
    }
    return true;
}

struct Search {
    int edge[6][6]{};
    Ends core{}, without[6]{};
    std::vector<Star> stars;
    std::vector<Mask> used;
    std::vector<Bits> adjacent;
    std::vector<int> representative;

    Search() {
        int c = 0;
        for (int i = 1; i < 6; ++i) for (int j = 0; j < i; ++j) {
            Mask e = bit(i) | bit(j);
            core[c] = e;
            edge[i][j] = edge[j][i] = c;
            for (int t = 1; t < 6; ++t) if (!(e & bit(t))) without[t][c] = e;
            ++c;
        }
    }

    void enumerate(Star s, Ends ends, Mask seen, int i) {
        if (i == 6) {
            if (misses(ends, 7)) {
                stars.push_back(s);
                used.push_back(seen);
            }
            return;
        }
        for (int c = 0; c < 15; ++c) {
            if ((seen & bit(c)) || (core[c] & bit(i))) continue;
            s[i] = c;
            ends[c] |= bit(i) | bit(6);
            enumerate(s, ends, seen | bit(c), i + 1);
            ends[c] = core[c];
        }
    }

    // One joining colour must work for every omitted old ordinary vertex.
    bool compatible(int i, int j) const {
        const auto& a = stars[i];
        const auto& b = stars[j];
        for (int u = 0; u < 6; ++u) if (a[u] == b[u]) return false;
        Mask allowed = all ^ (used[i] | used[j]);
        for (int t = 1; t < 6 && allowed; ++t) {
            Ends ends = without[t];
            for (int u = 0; u < 6; ++u) if (u != t) {
                ends[a[u]] |= bit(u) | bit(6);
                ends[b[u]] |= bit(u) | bit(7);
            }
            // If all splits already miss, adding an edge cannot help.
            if (misses(ends, t)) continue;
            for (Mask left = allowed; left; left &= left - 1) {
                int c = std::countr_zero(left);
                Ends full = ends;
                full[c] |= bit(6) | bit(7);
                if (!misses(full, t)) allowed ^= bit(c);
            }
        }
        return allowed != 0;
    }

    // Free reordering of 1..5. Each colour follows its unique old edge.
    // Compute each representative's row directly and transport its neighbours.
    void buildGraph() {
        int n = int(stars.size());
        assert(n == 25740 && std::is_sorted(stars.begin(), stars.end()));
        std::map<Star, int> index;
        for (int i = 0; i < n; ++i) index[stars[i]] = i;
        assert(int(index.size()) == n);
        std::vector<std::vector<int>> images;
        Star p = {0,1,2,3,4,5};
        do {
            int colour[15]{};
            for (int i = 1; i < 6; ++i) for (int j = 0; j < i; ++j)
                colour[edge[i][j]] = edge[p[i]][p[j]];
            images.emplace_back(n);
            for (int i = 0; i < n; ++i) {
                Star s{};
                for (int j = 0; j < 6; ++j) s[p[j]] = colour[stars[i][j]];
                images.back()[i] = index.at(s);
            }
        } while (std::next_permutation(p.begin() + 1, p.end()));

        adjacent.assign(n, Bits((n + 63) / 64));
        representative.assign(n, -1);
        int orbits = 0, pairs = 0;
        for (int i = 0; i < n; ++i) if (representative[i] < 0) {
            ++orbits;
            std::vector<int> neighbours;
            for (int j = 0; j < n; ++j) if (compatible(i, j)) neighbours.push_back(j);
            for (const auto& image : images) {
                int u = image[i];
                if (representative[u] >= 0) {
                    assert(representative[u] == i);
                    continue;
                }
                representative[u] = i;
                for (int j : neighbours) {
                    int v = image[j];
                    assert(u != v);
                    adjacent[u][v/64] |= Word(1) << (v%64);
                    pairs += u < v;
                }
            }
        }
        auto has = [&](int i, int j) { return (adjacent[i][j/64] >> (j%64)) & 1; };
        for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j)
            assert(has(i,j) == has(j,i));
        assert(orbits == 220 && pairs == 82530630);
        std::cout << n << " stars, " << orbits << " orbits, " << pairs << " pairs\n";
    }

    // Slot 15*i+c is the required use of colour c at old vertex i.
    Bits slots[90];
    int remaining[10][60]{};
    Active candidates[10];
    int visits[10]{};

    bool extend(int k, int u) {
        auto& next = candidates[k+1];
        next.clear();
        int total = 0;
        for (auto [w, m] : candidates[k]) {
            Word z = m & adjacent[u][w];
            if (z) {
                next.emplace_back(w, z);
                total += std::popcount(z);
            }
        }
        if (total < 9-k) return false;
        int n = 0;
        for (int i = 0; i < 60-6*k; ++i) {
            int t = remaining[k][i];
            if (stars[u][t/15] != t%15) remaining[k+1][n++] = t;
        }
        assert(n == 54-6*k);
        return possible(k+1);
    }

    // Branch on the uncovered slot with the fewest available stars.
    bool possible(int k) {
        ++visits[k];
        int freq[90]{}, best = -1;
        for (auto [w, z] : candidates[k]) for (; z; z &= z - 1) {
            int u = 64*w + std::countr_zero(z);
            for (int i = 0; i < 6; ++i) ++freq[15*i + stars[u][i]];
        }
        for (int i = 0; i < 60-6*k; ++i) {
            int t = remaining[k][i];
            if (!freq[t]) return false;
            if (best < 0 || freq[t] < freq[best]) best = t;
        }
        if (k == 9) return true;  // Any remaining star fills all six slots.
        for (auto [w, z] : candidates[k]) {
            for (Word m = z & slots[best][w]; m; m &= m - 1)
                if (extend(k, 64*w + std::countr_zero(m))) return true;
        }
        return false;
    }

    bool search() {
        int n = int(stars.size()), words = (n + 63) / 64;
        for (auto& slot : slots) slot.resize(words);
        for (int w = 0; w < words; ++w) candidates[0].emplace_back(w, 0);
        std::vector<int> degree(n), order(n);
        std::iota(order.begin(), order.end(), 0);
        for (int u = 0; u < n; ++u) {
            candidates[0][u/64].second |= Word(1) << (u%64);
            for (int i = 0; i < 6; ++i)
                slots[15*i + stars[u][i]][u/64] |= Word(1) << (u%64);
            for (Word m : adjacent[u]) degree[u] += std::popcount(m);
            assert(degree[u] == degree[representative[u]]);
        }
        int free = 0;
        for (int i = 0; i < 6; ++i) for (int c = 0; c < 15; ++c)
            if (!(core[c] & bit(i))) remaining[0][free++] = 15*i+c;
        assert(free == 60);
        std::sort(order.begin(), order.end(), [&](int i, int j) {
            if (degree[i] != degree[j]) return degree[i] < degree[j];
            if (representative[i] != representative[j]) return representative[i] < representative[j];
            return i < j;
        });
        // Only the least star in the proposed cover is fixed in advance.
        for (int u : order) {
            candidates[0][u/64].second ^= Word(1) << (u%64);
            if (representative[u] == u && extend(0, u)) return true;
        }
        return false;
    }
};

// A rainbow core on 0..5 for which every direct extension has minimum 45.
// Row i gives the colours from i+6 to all smaller vertices in order.
void sharpness(const Search& s) {
    constexpr int rows[10][15] = {
        { 2, 3, 4,14,10, 8},
        { 4, 5,10, 7,12, 6,11},
        {14, 1, 3, 2,11, 9, 6, 0},
        { 7, 8, 0,10,13, 5,12, 2, 4},
        {13, 6, 7,12, 1, 4, 0, 8, 5, 9},
        { 5,14,11, 8, 3, 0, 9, 1,13, 6, 2},
        { 9,10, 6,11, 5, 2,13, 3, 7, 1,14,12},
        {11,12, 9, 6, 4, 1, 7,13, 8,14, 3,10, 0},
        { 8,13,14, 0, 2, 3, 1, 9,12,11,10, 7, 4, 5},
        {12, 9,13, 1, 0, 7, 5,14,10, 3,11, 4, 8, 2, 6}
    };
    Mask seen[16]{};
    for (int i = 1; i < 16; ++i) for (int j = 0; j < i; ++j) {
        int c = i < 6 ? s.edge[i][j] : rows[i-6][j];
        assert(0 <= c && c < 15);
        seen[i] |= bit(c);
        seen[j] |= bit(c);
    }
    for (Mask used : seen) assert(used == all);
    for (const auto& row : rows) {
        Ends ends = s.core;
        for (int j = 0; j < 6; ++j) ends[row[j]] |= bit(j) | bit(6);
        assert(misses(ends, 7, 44) && !misses(ends, 7, 45));
    }
}

int main() {
    Search s;
    sharpness(s);
    s.enumerate({}, s.core, 0, 0);
    s.buildGraph();
    assert(!s.search());
    const int expected[] = {0,220,26220,804344,4083415,1276100,8538,2,0,0};
    std::cout << "Calls after choosing 1..9 stars";
    for (int i = 1; i < 10; ++i) {
        assert(s.visits[i] == expected[i]);
        std::cout << ' ' << s.visits[i];
    }
    std::cout << "\nNo compatible cover\n";
}
