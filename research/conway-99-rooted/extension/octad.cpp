// Read the 27-site patterns produced by octad.py, fill D--G, then place
// the 15 remaining points of value two. Emit the 42-site candidates
// for which we have no negative minor from the selected leading minors.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using Bits = uint64_t;
using Rows = array<Bits, 42>;

constexpr Bits bit(int i) { return Bits{1} << i; }
constexpr Bits interval(int i, int n) { return bit(n) - bit(i); }
constexpr Bits C = interval(3, 6), R = interval(6, 9), W = C | R;
constexpr Bits L = interval(9, 11), K = interval(12, 21), D = interval(21, 27);
constexpr Bits pos = interval(11, 16) | interval(21, 25);
constexpr Bits neg = interval(16, 21) | interval(25, 27);
int sign_sum(Bits v) { return popcount(v & pos) - popcount(v & neg); }
int take(Bits& s) {
    int i = countr_zero(s);
    s &= s - 1;
    return i;
}

Rows h;
uint64_t patterns, wings, balanced, placed, forwarded;

int room(int i, int j) {
    return 2 - int((h[i] >> j) & 1) - popcount(h[i] & h[j]);
}

// Use scaled minors of the principal block omitting p and the last D site.
// A minor of order t is divisible by 9^(t-1) by subtracting its first row.
// The first denominator 9 accounts for this scaling. A zero pivot or a
// large minor simply forwards the candidate to the next check.
bool negative_minor() {
    int index[40], n = 0;
    for (int i = 0; i < 42; ++i)
        if (i != 2 && i != 26) index[n++] = i;

    int64_t a[40][40];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j <= i; ++j)
            a[i][j] = i == j ? 28 : (h[index[i]] & bit(index[j])) ? -8 : 1;

    int64_t den = 9;
    constexpr int64_t limit = int64_t{1} << 61;
    for (int k = 0; k < n; ++k) {
        int64_t pivot = a[k][k];
        if (pivot <= 0) return pivot < 0;
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j <= i; ++j) {
                __int128_t z = __int128_t(pivot) * a[i][j] - __int128_t(a[i][k]) * a[j][k];
                __int128_t value = z / den;
                assert(value * den == z);
                if (value < -limit || value > limit) return false;
                a[i][j] = int64_t(value);
            }
        }
        den = pivot;
    }
    return false;
}

int capacity[27][27], any_high[27], signed_high[27];
Bits pair_w[15], choice[15];

// Each candidate needs one unit of every pair capacity listed here.
// It also uses one of the high-neighbour slots at each non-W contact.
struct Candidate {
    Bits sites;
    int n = 0;
    array<int*, 12> costs{};
    bool allowed() const {
        for (int i = 0; i < n; ++i) if (*costs[i] == 0) return false;
        return true;
    }
    void add(int amount) const {
        for (int i = 0; i < n; ++i) *costs[i] += amount;
    }
};
vector<Candidate> candidates[15];

void place(Bits unused) {
    if (!unused) {
        for (int i = 9; i <= 10; ++i) {
            int d = sign_sum(h[i]);
            for (Bits y : choice)
                if (y & bit(i)) d += popcount(y & C) - popcount(y & R);
            if (d != 0 || any_high[i]) return;
        }
        ++placed;
        Rows save = h;
        for (int i = 0; i < 15; ++i) {
            h[27 + i] = choice[i];
            for (Bits s = choice[i]; s; ) h[take(s)] |= bit(27 + i);
        }
        if (!negative_minor()) {
            ++forwarded;
            for (Bits s : h) cout << s << ' ';
            cout << '\n';
        }
        h = save;
        return;
    }
    int fewest = 1000, row = -1;
    for (Bits s = unused; s; ) {
        int i = take(s), count = 0;
        for (const Candidate& c : candidates[i])
            if (c.allowed() && ++count >= fewest) break;
        if (!count) return;
        if (count < fewest) fewest = count, row = i;
        if (fewest == 1) break;
    }
    for (auto& c : candidates[row]) {
        if (!c.allowed()) continue;
        bool possible = true;
        for (Bits s = (bit(15) - 1) ^ unused; s; ) {
            int j = take(s);
            if (popcount(c.sites & choice[j]) > 2) possible = false;
            // Order the two rows when they have the same W label.
            if (pair_w[j] == pair_w[row] && (j < row) != (choice[j] < c.sites))
                possible = false;
        }
        if (!possible) continue;
        choice[row] = c.sites;
        c.add(-1);
        place(unused ^ bit(row));
        c.add(1);
    }
}

void propose(int k, Bits exterior) {
    int d = popcount(pair_w[k] & C) - popcount(pair_w[k] & R);
    if (sign_sum(exterior) != -d) return;
    Candidate c{pair_w[k] | exterior};
    Bits once = 0, twice = 0;
    for (Bits s = c.sites; s; ) {
        int i = take(s);
        Bits v = h[i] | bit(i);
        if (v & twice) return;
        twice |= v & once;
        once |= v;
        if (i < 9) continue;
        // For L the two kinds share a single quota.
        int* slot = i >= 11 && d ? &signed_high[i] : &any_high[i];
        if (!*slot) return;
        c.costs[c.n++] = slot;
        for (Bits a = c.sites & (bit(i) - 1); a; ) {
            int j = take(a);
            if (!capacity[i][j]) return;
            c.costs[c.n++] = &capacity[i][j];
        }
    }
    assert(c.n <= 12);
    candidates[k].push_back(c);
}

// A completed 27-site pattern. The unknown contacts with nonzero q or d
// all belong to the independent set of 15 still to place.
void extend() {
    ++wings;
    int total = 0;
    for (int i = 9; i < 27; ++i) {
        int q = i < 11 ? -1 : i == 11 ? 2 : i >= 21 ? 1 : 0;
        int sum = popcount(h[i] & D) - popcount(h[i] & L) + 2 * int(bool(h[i] & bit(11)));
        int twice = 6 - 3 * q - sum;
        if (twice < 0 || twice % 2) return;
        any_high[i] = twice / 2;
        if (i < 11) continue;
        int z = 1 + sign_sum(bit(i)) * sign_sum(h[i]);
        if (z < 0 || z % 2 || z > twice) return;
        signed_high[i] = z / 2;
        any_high[i] -= signed_high[i];
        total += signed_high[i];
    }
    if (total != 10) return;
    ++balanced;
    for (int i = 9; i < 27; ++i)
        for (int j = 3; j < i; ++j) capacity[i][j] = room(i, j);
    for (int k = 0; k < 15; ++k) {
        candidates[k].clear();
        for (int i = 12; i < 21; ++i) {
            for (int j = 12; j < i; ++j)
                if (capacity[i][j]) propose(k, bit(i) | bit(j));
            for (int j = 9; j < 11; ++j)
                if (capacity[i][j])
                    for (int t = 21; t < 27; ++t) propose(k, bit(i) | bit(j) | bit(t));
        }
        if (candidates[k].empty()) return;
    }
    place(bit(15) - 1);
}

// Add a single new edge, changing only the counts for its endpoints.
bool fits(int i, int j) {
    if (room(i, j) <= 0) return false;
    for (Bits v = h[i]; v; ) if (room(take(v), j) <= 0) return false;
    for (Bits v = h[j]; v; ) if (room(take(v), i) <= 0) return false;
    return true;
}

array<vector<Bits>, 21> options;
array<int, 9> order;
int free_slots[27];

void fill_wing(int a, int left) {
    if (a == 9) {
        if (!left) extend();
        return;
    }
    int i = order[a];
    for (Bits subset : options[i]) {
        if (popcount(subset) > left || left - popcount(subset) > 2 * (8 - a)) continue;
        Bits done = 0;
        for (Bits s = subset; s; ) {
            int j = take(s);
            if (!free_slots[j] || !fits(i, j)) break;
            --free_slots[j];
            h[i] |= bit(j);
            h[j] |= bit(i);
            done |= bit(j);
        }
        if (done == subset) fill_wing(a + 1, left - popcount(done));
        for (Bits s = done; s; ) {
            int j = take(s);
            h[i] ^= bit(j);
            h[j] ^= bit(i);
            ++free_slots[j];
        }
    }
}

void start() {
    for (int i = 0; i < 27; ++i)
        for (int j = 0; j < i; ++j) if (room(i, j) < 0) return;
    int n = 0;
    for (int i = 3; i < 9; ++i)
        for (int j = 3; j < i; ++j)
            for (int t = 0; t < room(i, j); ++t) {
                assert(n < 15);
                pair_w[n++] = bit(i) | bit(j);
            }
    assert(n == 15);
    for (int j = 21; j < 27; ++j) free_slots[j] = 2 - popcount(h[j] & L);
    for (int i = 12; i < 21; ++i) {
        options[i].clear();
        for (Bits s = D; ; s = (s - 1) & D) {
            int degree = popcount(h[i] & L) + popcount(s);
            if (degree == 0 || degree == 2) {
                // Each contact of this sign with a signed high point
                // must have the opposite sign.
                int m = 1 + sign_sum(bit(i)) * sign_sum(h[i] | s);
                if (m >= 0) options[i].push_back(s);
            }
            if (!s) break;
        }
        order[i - 12] = i;
    }
    stable_sort(order.begin(), order.end(), [](int i, int j) {
        return options[i].size() < options[j].size();
    });
    fill_wing(0, 10);
}

int main() {
    while (cin >> h[0]) {
        for (int i = 1; i < 27; ++i) if (!(cin >> h[i])) return 1;
        ++patterns;
        start();
    }
    assert(patterns == 4176 && wings == 15460286 && balanced == 3681676);
    assert(placed == 418141 && forwarded == 3150);
    cerr << "patterns " << patterns << " wings examined " << wings
         << " balanced " << balanced << " placed " << placed
         << " forwarded " << forwarded << '\n';
}
