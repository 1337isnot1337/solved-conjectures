// Exact crossing-exchange counts. Run as in repair.md.
#include <algorithm>
#include <cassert>
#include <cstdio>

#ifdef NDEBUG
#error "Keep assertions enabled."
#endif

using Int = __int128_t;

Int choose(int n, int k) {
    assert(0 <= k && k <= n);
    Int v = 1;
    for (int i = 1; i <= k; ++i) v = v * (n - i + 1) / i;
    return v;
}

Int pairs(int n) {
    assert(n >= 0 && n % 2 == 0);
    Int v = 1;
    for (int i = 1; i < n; i += 2) v *= i;
    return v;
}

int ceil_ratio(Int a, Int b) {
    assert(a >= 0 && b > 0 && a <= b * 10000000);
    return int((a + b - 1) / b);
}

struct Price {
    int base, root, inside, outside, edges;
    int operator()(int count, int z, int l, int h, int e) const {
        return base * count + root * z + inside * l + outside * h + edges * e;
    }
};

// Coefficients for the bound per layout, in units of 1/60.
const Price direct[3][6] = {
    {{}, {}, {480, 0, 0, 255, -60}, {585, 30, 135, 230, -45}},
    {{}, {}, {600, 0, 0, 312, 0}, {840, 0, 120, 352, -40},
     {920, -40, 230, 340, -40}},
    {{}, {}, {840, 0, 60, 350, -60}, {1080, -30, 90, 435, -30},
     {1260, 0, 240, 460, -60}, {1290, 60, 390, 425, -45}}
};

// Threshold certificates in units of 1/72 except t, which is an integer.
constexpr int unit = 72;
struct Row {
    Price price;
    int norm, t;
};
enum Test { All, Ordinary, Protect, Cases };
const Row table[Cases][6] = {
    {{}, {},
     {{288, 96, 216, 264, 0}, 4056, 0},
     {{432, 72, 261, 342, -36}, 5364, 0},
     {{540, 36, 342, 396, -36}, 5796, 0},
     {{608, 24, 376, 416, -32}, 6232, 0}},
    {{}, {},
     {{288, 0, 144, 288, 0}, 4032, 0},
     {{360, -24, 264, 360, 24}, 5712, 0},
     {{504, 0, 324, 396, -12}, 5568, 0},
     {{504, 0, 360, 432, 0}, 6336, 0}},
    {{}, {},
     {{288, 144, 216, 288, 0}, 5976, 21},
     {{438, 78, 288, 386, -6}, 6876, 27},
     {{610, 38, 362, 432, -36}, 7187, 32},
     {{680, 22, 410, 450, -32}, 7614, 35}}
};
#ifdef TWO_EXCHANGE
#include "two-exchange.h"
#else
const Row &all_row(int k) { return table[All][k]; }
int extra_hit(int, int) { return 0; }
int extra_failed(int, int) { return 0; }
#endif

int m; // ordinary triples, root 0 present exactly when m is odd
int degree[12], from[17], to[17];
Int total, excess[Cases][6][2][8], sides[10][6][20];

#ifdef COST_ONE
// Optional weighted counts on one and two marked triples.
// Per-edge increases for an exchange that isolates a rooted triple.
Int singleton[6][2][8][2];
void observe_side(int loops, int ends, int graph[12][12], Int weight);
void observe_charge(int k, int z, int g, int mask, int graph[12][12], Int weight);
#endif

void evaluate() {
    // Count the vertex labellings and assignments of three ports to each triple.
    Int weight = 1;
    int last = 1 - m % 2, loops = 0, graph[12][12] = {}, incidence[12] = {};
    int index = 0;
    for (int v = 0; v <= m; ++v) {
        int old = last;
        while (index < (3 * m + 1) / 2 && from[index] == v) {
            int w = to[index];
            last = std::max(last, w);
            if (v == w) ++loops;
            ++graph[v][w];
            if (v != w) ++graph[w][v];
            incidence[v] ^= 1 << index;
            incidence[w] ^= 1 << index;
            ++index;
        }
        weight *= choose(m - old, last - old);
        if (v) weight *= 6;
    }
    assert(last == m && (m % 2 == 0 || to[0] == 1));
    int divisor = 1 << loops;
    for (int v = 0; v <= m; ++v)
        for (int w = v + 1; w <= m; ++w) {
            if (graph[v][w] == 2) divisor *= 2;
            if (graph[v][w] == 3) divisor *= 6;
        }
    assert(weight % divisor == 0);
    weight /= divisor;
    total += weight;

    // A damaging exchange closes a side with exactly two boundary edges.
    int limit = 1 << (m + 1);
    int damage[2][12][12] = {}, boundary[4096], bridges = 0;
    int step = m % 2 ? 2 : 4; // omit vertex 0 and, in even orders, also vertex 1
    boundary[0] = 0;
    for (int s = step; s < limit; s += step) {
        int mask = boundary[s & (s - 1)] ^ incidence[__builtin_ctz(s)];
        boundary[s] = mask;
        assert(mask != 0);
        if (__builtin_popcount(mask) == 1) ++bridges;
        if (m % 2 == 0 || m < 7 || __builtin_popcount(mask) != 2) continue;
        int i = __builtin_ctz(mask), j = __builtin_ctz(mask & (mask - 1));
        int x = from[i], y = to[i], a = from[j], b = to[j];
        if (((s >> x) ^ (s >> a)) & 1) std::swap(a, b);
        int size = __builtin_popcount(s);
        int short_side = std::min(size, m - size);
        for (int j0 = 0; j0 <= (short_side >= 2); ++j0) {
            if (x && b) { ++damage[j0][x][b]; ++damage[j0][b][x]; }
            if (y && a) { ++damage[j0][y][a]; ++damage[j0][a][y]; }
        }
    }
    if (m < 11) {
        int u = 2 * bridges - m % 2;
        assert(0 <= u && u < 20 && loops <= 5);
        sides[m][loops][u] += weight;
#ifdef COST_ONE
        if (m >= 6) observe_side(loops, u, graph, weight);
#endif
        if (m < 7 || m % 2 == 0) return;
    }

    // For every marked side s, count exchanges going from s to its complement.
    int row[2][12] = {}, cross[2][4096] = {}, internal[4096] = {}, self[4096] = {};
    for (int x = 1; x <= m; ++x)
        for (int y = 1; y <= m; ++y)
            for (int i = 0; i < 2; ++i) {
                assert(damage[i][x][y] <= 9);
                row[i][x] += damage[i][x][y];
            }
    for (int s = 2; s < limit; s += 2) {
        int k = __builtin_popcount(s);
        if (k > m / 2) continue;
        int x = __builtin_ctz(s), rest = s & (s - 1);
        for (int i = 0; i < 2; ++i) cross[i][s] = cross[i][rest] + row[i][x];
        internal[s] = internal[rest];
        for (int bits = rest; bits; bits &= bits - 1) {
            int y = __builtin_ctz(bits);
            for (int i = 0; i < 2; ++i) cross[i][s] -= 2 * damage[i][x][y];
            internal[s] += graph[x][y];
        }
        self[s] = self[rest] + graph[x][x];
        if (k < 2) continue;
        int z = (s >> 1) & 1, l = self[s], h = loops - l, e = internal[s];
        int d = cross[0][s];
        assert(0 <= d && d <= 9 * k * (m - k));
        assert(60 * d <= direct[(m - 7) / 2][k](1, z, l, h, e));
        if (m == 11) {
            assert(2 * (l + e) <= 3 * k - z);
            for (int test = 0; test < Cases; ++test) {
                const Row &r = test == All ? all_row(k) : table[test][k];
                int v = test == Ordinary ? cross[1][s] : d;
#if defined(TWO_EXCHANGE) && (TWO_EXCHANGE == 3 || TWO_EXCHANGE == 5)
                if (test == All) v += extra_hit(k, cross[1][s]);
#elif defined(TWO_EXCHANGE) && TWO_EXCHANGE == 4
                if (test == All) v += extra_hit(k, d - cross[1][s]);
#else
                if (test == All) v += extra_hit(k, d);
#endif
                if (test == Protect) v += 2 * std::max(0, d - r.t);
                int raw = unit * v - r.price(1, z, l, h, e);
#if defined(TWO_EXCHANGE) && (TWO_EXCHANGE == 3 || TWO_EXCHANGE == 5)
                // Start with weight 2/3 on every isolation. Restore the
                // extra weight needed for one or two labels below.
                if (test == All) raw -= (unit / 3) * (d - cross[1][s]);
#endif
                int charge = std::max(0, raw);
                excess[test][k][z][l + e] += weight * charge;
#ifdef COST_ONE
#if !defined(TWO_EXCHANGE) || TWO_EXCHANGE == 3 || TWO_EXCHANGE == 5
                if (test == All && d > cross[1][s]) {
                    int roots = d - cross[1][s];
                    int loops_away = z ? h : l;
                    assert(loops_away <= roots && roots <= 8);
                    int surplus = unit * (v + roots) - r.price(1, z, l, h, e);
                    int delta = std::max(0, surplus) - charge;
                    assert(0 <= delta && delta <= (4 * unit / 3) * roots);
                    Int amount = weight * delta * (840 / roots);
                    singleton[k][z][l + e][0] += amount * loops_away;
                    singleton[k][z][l + e][1] += amount * (roots - loops_away);
                }
#endif
                if (test == All && charge > 0)
                    observe_charge(k, z, l + e, s, graph, weight * charge);
#endif
            }
        }
    }
}

// Process vertices in discovery order. "next" is the first unused vertex.
void generate(int i, int lower, int next, int index) {
    if (2 * index == 3 * m + m % 2) {
        evaluate();
        return;
    }
    while (i < next && !degree[i]) {
        ++i;
        lower = i;
    }
    if (i == next) return;
    for (int j = lower; j <= next && j <= m; ++j) {
        if (degree[j] < (i == j ? 2 : 1)) continue;
        --degree[i];
        --degree[j];
        from[index] = i;
        to[index] = j;
        generate(i, j, std::max(next, j + 1), index + 1);
        ++degree[i];
        ++degree[j];
    }
}

// Recount connected matchings independently using the first component.
Int connected(int t) {
    if (t % 2 == 0) {
        Int count = pairs(3 * t);
        for (int j = 2; j < t; j += 2)
            count -= choose(t - 1, j - 1) * connected(j) * pairs(3 * (t - j));
        return count;
    }
    Int count = pairs(3 * t + 1);
    for (int j = 1; j < t; j += 2)
        count -= choose(t, j) * connected(j) * pairs(3 * (t - j));
    return count;
}

int bridge_ends(int k, int loops) {
    int r = 1 + k / 2;
    if (k % 2) return 2 * (r + loops - 1) - 1;
    return 2 * std::max(0, r + loops - 3);
}

// Minimum of multiplier * R_min - price across loop counts.
int margin(int k, int multiplier, Price price) {
    int best = 1000000;
    for (int a = 0; a <= 1 + k / 2; ++a)
        for (int b = 0; b <= 1 + (m - k) / 2; ++b) {
            int r = 9 * k * (m - k) - bridge_ends(k, a) * bridge_ends(m - k, b);
            int v = price(3 * m - 1, 3 * k - k % 2, 3 * k - a, 3 * (m - k) - b,
                          9 * k * (k - 1) / 2 - 3 * k / 2 + a);
            best = std::min(best, multiplier * r - v);
        }
    return best;
}

// Average all support choices on each union of two alternating matchings.
int orders, fixed_cost[Cases][6][2][8], best[Cases][6];
int next_edge[17];
void cycles(int first, int lower) {
    if (first < 17) {
        for (int len = lower; first + len <= 17; ++len) {
            for (int i = first; i < first + len; ++i)
                next_edge[i] = (i == first + len - 1 ? first : i + 1);
            cycles(first + len, first == 0 ? 2 : len);
        }
        return;
    }
    ++orders;
    Int sum[Cases][6] = {};
    // Index 0 is the c-edge containing the root. For i>0, the two
    // positions on c-edge i are both selected or both outside the support.
    for (int mask = 0; mask < (1 << 17); mask += 2) {
        int b = __builtin_popcount(mask);
        int k = 0;
        for (int i = 2; i <= 5; ++i)
            if (3 * i / 2 == b) k = i;
        if (!k) continue;
        int selected = mask + k % 2, z = 0, g = 0;
        for (int i = 0; i < 17; ++i) {
            int inside = (selected >> i) & 1;
            if (!next_edge[i]) z = inside;
            else if (inside && ((selected >> next_edge[i]) & 1)) ++g;
        }
        for (int test = 0; test < Cases; ++test)
            sum[test][k] += fixed_cost[test][k][z][g];
    }
    for (int test = 0; test < Cases; ++test)
        for (int k = 2; k <= 5; ++k)
            best[test][k] = std::max(best[test][k],
                                    ceil_ratio(sum[test][k], choose(16, 3 * k / 2)));
}

void costs() {
    for (int k = 2; k <= 5; ++k) {
        Int all = 0;
        for (int z = 0; z <= 1; ++z) {
            int x = 3 * k - z, y = 32 - x;
            for (int g = 0; 2 * g <= x; ++g) {
                int u = x - 2 * g;
                Int count = choose(11, k) * (z ? 3 * k : 33 - 3 * k);
                count *= choose(x, 2 * g) * pairs(2 * g) * pairs(y - u);
                for (int i = 0; i < u; ++i) count *= y - i;
                all += count;
                for (int test = 0; test < Cases; ++test)
                    fixed_cost[test][k][z][g] =
                        ceil_ratio(32000 * excess[test][k][z][g], count);
            }
        }
        assert(all == choose(11, k) * pairs(34));
    }
    cycles(0, 2);
    assert(orders == 176);
}

// Average the remaining charge over both components of the failed colour.
int failed(int k, int test, int allowance) {
    const Row &r = test == All ? all_row(k) : table[test][k];
    Int sum = 0;
    for (int a = 0; a <= 5; ++a)
        for (int x = 0; x < 20; ++x) {
            if (!sides[k][a][x]) continue;
            for (int b = 0; b <= 5; ++b)
                for (int y = 0; y < 20; ++y) {
                    if (!sides[11 - k][b][y]) continue;
                    int repairs = 9 * k * (11 - k) - x * y;
                    int v = r.price(32, 3 * k - k % 2, 3 * k - a, 33 - 3 * k - b,
                                    9 * k * (k - 1) / 2 - 3 * k / 2 + a);
                    int target = test == Protect ? 3 * repairs - 4 * r.t - allowance
                                                 : 2 * repairs - allowance;
                    if (test == All) target -= extra_failed(k, repairs);
                    int charge = std::max(0, r.norm + v - target * unit);
                    sum += sides[k][a][x] * sides[11 - k][b][y] * charge;
                }
        }
    return ceil_ratio(1000 * sum, pairs(3 * k + k % 2) * pairs(34 - 3 * k - k % 2));
}

int bound(int test, int extra = 0) {
    int bad = 0;
    for (int k = 2; k <= 5; ++k) {
        int c = best[test][k], f = failed(k, test, test == Protect ? 21 : 0);
        Int supports = 33 * choose(16, 3 * k / 2) * choose(11, k);
        int loss = ceil_ratio(1000 * supports * (c + f),
                              choose(33, 3 * k) * (table[test][k].norm + extra * unit));
        std::printf("test=%d k=%d cost=%d failed=%d ppm=%d\n", test, k, c, f, loss);
        bad += loss;
    }
    std::printf("extra=%d total=%d\n", extra, bad);
    return bad;
}

#ifndef COST_ONE
int main() {
    for (m = 2; m <= 11; ++m) {
        if (m == 10) continue;
        total = 0;
        degree[0] = m % 2;
        std::fill(degree + 1, degree + m + 1, 3);
        if (m % 2) generate(0, 1, 1, 0);
        else generate(1, 1, 2, 0);
        assert(total == connected(m));
        if (m < 7 || m % 2 == 0) continue;
        int j = (m - 1) / 2;
        for (int k = 2; k <= m / 2; ++k) {
            int a = margin(k, 60 * j, direct[(m - 7) / 2][k]);
            assert(a > 0);
            std::printf("n=%d k=%d margin=%d repairs=%d\n", 3 * m, k, a,
                        ceil_ratio(a, 60 * j));
        }
    }
    costs();
    assert(bound(All) <= 100987);
    assert(bound(Ordinary) <= 57221);
    assert(bound(Protect) <= 65576);
    assert(bound(Protect, 6) <= 61369);
    assert(bound(Protect, 51) <= 41460);
}
#endif
