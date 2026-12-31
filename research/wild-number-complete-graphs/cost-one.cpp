// Weighted marked triples and coarsenings. See cost-one.md.
#include <algorithm>
#include <cassert>
#include <cstdio>
#ifdef PATH_COUNTS
#include <vector>
#endif

#define COST_ONE
namespace starting {
#include "avoidance.cpp"

I square_sum; // Upper bound on the sum of squared degrees for this m.

// Upper bound on the sum of h^2 over the 33 * choose(16,b) closed supports of size 3k.
I second_bound(int k, I first) {
    int b = 3 * k / 2, s = k % 2;
    I a = square_sum, t = 12 * m - 3 * 528;
    I B = (1 + s) * (3 * m - 528);
    I C = 27 * m + 528;
    I xx[] = {s ? 33LL * (m - 16) * (m - 16) : 27LL * m * m + a,
              27 * a + 9 * m * m - 186 * m + 528 + t,
              12 * (B + 3 * C)};
    I xy[] = {(m - 16) * B, 92 * 2 * B, 12 * B};
    I yy[] = {32 * (1 + s) * B, (32 + 4 * s) * 2 * B, (4 + 4 * s) * B};
    I answer = 8 * C * choose(10, b - 3);
    for (int j = 0; j <= 2; ++j) {
        answer += xx[j] * choose(10, b - 6 + j);
        answer += 2 * xy[j] * choose(10, b - 5 + j);
        answer += yy[j] * choose(10, b - 4 + j);
    }
    if (s) answer += 2 * b * first - 33 * b * b * choose(16, b);
    return answer;
}

// Quadratic corrections in the two support counts.
I corrected(int k, const Table &x, const Table &y, I left, I right, int lo, int hi) {
    constexpr int charges[4][5][4] = {
        {{2560980, 285239, 0, 297}, {2411480, 283658, 0, 291}, {2108822, 266434, 0, 240},
          {2064788, 237989, 0, 176}, {2076729, 248750, 0, 199}},
        {{1474039, 341166, 17293, 556}, {1437723, 336460, 17240, 524},
          {1231021, 319164, 11116, 425}, {1210641, 180504, 10080, 0}, {1134516, 175835, 7433, 0}},
        {{1157195, 562553, 10561, 1693}, {1132673, 558783, 10010, 1630},
          {1044955, 580428, 8943, 1599}, {960630, 243785, 6254, 0}, {683582, 224079, 1148, 0}},
        {{875716, 666159, 5311, 2938}, {873567, 665267, 5318, 2901},
          {831004, 660457, 4745, 2700}, {533542, 355739, 522, 0}, {518754, 325172, 626, 0}}
    };
    I n = 33 * choose(16, 3 * k / 2);
    I sx = second_bound(k, left), sy = second_bound(11 - k, right);
    assert(sx * n >= left * left && sy * n >= right * right);
    I best = scale;
    for (const auto &row : charges[k - 2]) {
        I a = row[0], b = row[1], c = row[2], d = row[3], peak = -inf;
        assert(c >= 0 && d >= 0);
        for (int i = x.first; i <= x.last; ++i) if (x.value[i] >= 0)
            for (int j = max(y.first, lo - i); j <= min(y.last, hi - i); ++j)
                if (y.value[j] >= 0)
                    peak = max(peak, up(x.value[i] * y.value[j], scale)
                               + i * (a - c * i) + j * (b - d * j));
        assert(peak != -inf);
        best = min(best, peak + up(c * sx + d * sy - a * left - b * right, n));
    }
    assert(best >= 0);
    return best;
}

constexpr int data[4][9] = {
    {2, 2, 7, 7350, 7350, 280, 4039, 4039, 0},
    {2, 3, 6, 6650, 2300, 330, 5500, 1710, 221},
    {2, 4, 5, 7200, 970, 550, 5900, 680, 365},
    {3, 4, 4, 2170, 865, 865, 1660, 628, 628}
};

// Sorted excess degrees of the 33 vertices, in a band for the top three.
// State (s,d) maximizes the square sum for prefix sum s and last entry >= d.
int square_bound(int lost, int a) {
    static int dp[2][1057][33];
    int total = 3 * lost;
    for (int d = 0; d <= 32; ++d) dp[0][0][d] = 0;
    int lo = 0, hi = 0;
    for (int i = 1; i <= 33; ++i) {
        int cap = min({32 * i, total, lost + i * (i - 1),
                       (total + i * (i - 1)) / 2,
                       total + min(i, 3) * (max(i, 3) - 1) - a});
        int floor_sum = (i * total + 32) / 33;
        if (i == 3) {
            cap = min(cap, a + 3);
            floor_sum = max(floor_sum, a);
        }
        if (cap < floor_sum) return -1;
        for (int s = floor_sum; s <= cap; ++s) {
            int best = -1;
            for (int d = 32; d >= 0; --d) {
                if (lo <= s - d && s - d <= hi) {
                    int prev = dp[(i - 1) % 2][s - d][d];
                    if (prev >= 0) best = max(best, prev + d * d);
                }
                dp[i % 2][s][d] = best;
            }
        }
        lo = floor_sum;
        hi = cap;
    }
    return dp[1][total][0];
}

I disjoint_lower() {
    int lost = 528 - m, bound = -1;
    for (int a = 9 * lost / 33; a <= min(96, lost + 6); a += 4)
        bound = max(bound, square_bound(lost, a));
    assert(bound >= 0);
    I A = 33 * 48 * 48 - 96 * 3 * lost + bound;
    square_sum = A;
    return m * (m - 1) - (432 * A + 9 * m * m) / 496;
}

Table lower[8];

// Minimum avoidance product plus the fixed linear penalty. Retain units of 1e-8.
I minimum(const int* x, const int* price) {
    const Table &a = lower[x[0]], &b = lower[x[1]], &c = lower[x[2]];
    I value = inf;
    for (int i = a.first; i <= a.last; ++i) if (a.value[i] >= 0)
        for (int j = b.first; j <= b.last; ++j) if (b.value[j] >= 0) {
            I ab = a.value[i] * b.value[j] / scale;
            I base = 1000LL * (price[0] * i + price[1] * j);
            for (int l = c.first; l <= c.last; ++l) if (c.value[l] >= 0) {
                I w = ab * c.value[l] / scale;
                value = min(value, w + base + 1000LL * l * price[2]);
            }
        }
    assert(value != inf);
    return value;
}

void supports() {
    for (const auto &row : data) {
        for (int val : row) std::printf("%d ", val);
        std::putchar('\n');
    }
    for (m = 176; m <= 528; ++m) {
        I initial = avoid(33, 0, false, disjoint_lower()).value[m];
        assert(0 <= initial && initial <= scale);
        I start = 2 * initial;
        for (int k = 2; k <= 5; ++k) start -= cuts(k);
        Table p = avoid(30, 0, true);
        I upper = -1;
        for (int h = max(m - 136, p.first); h <= p.last; ++h)
            upper = max(upper, p.value[h]);
        assert(0 <= upper && upper <= scale);
        std::printf("%d %lld %lld", m, start, upper);
        for (int k = 2; k <= 7; ++k) {
            Table &t = lower[k] = avoid(3 * k, 0, false);
            if (k % 2) t.first = max(t.first, 3 * k / 2);
            if (k == 2) t.last = min(t.last, 12);
        }
        for (const auto &row : data)
            for (int j : {3, 6}) std::printf(" %lld", minimum(row, row + j));
        std::putchar('\n');
    }
}

}  // namespace starting

#ifdef PATH_COUNTS
#include "path-counts.h"
#else
namespace repairs {
#include "repair.cpp"

struct Events {
    Int base = 0, one[13] = {}, two[13][13][4] = {};
};
Events bucket[6][2][8];

void observe_charge(int k, int z, int g, int mask, int graph[12][12], Int weight) {
    if (weight == 0) return;
    Events &e = bucket[k][z][g];
    int type[12], vertices[12], n = 0;
    e.base += weight;
    for (int v = 1; v <= m; ++v) {
        if ((mask >> v) & 1) continue;
        int r = 0;
        for (int s = mask; s; s &= s - 1) r += graph[v][__builtin_ctz(s)];
        int t = 8 * graph[v][0] + 4 * graph[v][v] + r;
        assert(0 <= t && t < 13);
        e.one[t] += weight;
        for (int j = 0; j < n; ++j) {
            int a = graph[v][vertices[j]];
            e.two[t][type[j]][a] += weight;
            e.two[type[j]][t][a] += weight;
        }
        type[n] = t;
        vertices[n++] = v;
    }
    assert(n == 11 - k);
}

// Pair this connected larger side with every connected smaller side.
void observe_side(int b, int y, int graph[12][12], Int weight) {
    int k = 11 - m;
    const Row &r = all_row(k);
    Int sum = 0;
    for (int a = 0; a <= 5; ++a)
        for (int x = 0; x < 20; ++x) {
            if (!sides[k][a][x]) continue;
            int v = r.price(32, 3 * k - k % 2, 3 * k - a, 33 - 3 * k - b,
                            9 * k * (k - 1) / 2 - 3 * k / 2 + a);
            int repairs = 9 * k * (11 - k) - x * y;
            int target = 2 * repairs - extra_failed(k, repairs);
            sum += sides[k][a][x] * std::max(0, r.norm + v - target * unit);
        }
    observe_charge(k, k % 2, 3 * k / 2, 0, graph, weight * sum);
}

void decimal(Int n) {
    assert(n >= 0);
    if (n >= 10) decimal(n / 10);
    putchar('0' + int(n % 10));
}

void write_events() {
    for (m = 2; m <= 11; ++m) {
        if (m == 10) continue;
        total = 0;
        degree[0] = m % 2;
        std::fill(degree + 1, degree + m + 1, 3);
        generate(m % 2 ? 0 : 1, 1, m % 2 ? 1 : 2, 0);
        assert(total == connected(m));
    }
    for (int k = 2; k <= 5; ++k)
        for (int z = 0; z <= 1; ++z)
            for (int g = 0; g <= (3 * k - z) / 2; ++g) {
                const Events &e = bucket[k][z][g];
                auto print = [&](int t, int u, int a, Int v) {
                    if (v) {
                        std::printf("%d %d %d %d %d %d ", k, z, g, t, u, a);
                        decimal(v);
                        std::putchar('\n');
                    }
                };
                if (2 * g + z == 3 * k) {
                    Int den = pairs(3 * k + z) * pairs(34 - 3 * k - z);
                    assert(ceil_ratio(1000 * e.base, den) == failed(k, All, 0));
                } else {
                    assert(e.base == excess[All][k][z][g]);
                }
                for (int j = 0; j <= 1; ++j)
                    print(-2, j, -1, singleton[k][z][g][j]);
                print(-1, -1, -1, e.base);
                for (int t = 0; t < 13; ++t) {
                    print(t, -1, -1, e.one[t]);
                    for (int u = 0; u < 13; ++u)
                        for (int a = 0; a <= 3; ++a) print(t, u, a, e.two[t][u][a]);
                }
            }
}

}  // namespace repairs

int main() {
#ifdef TWO_EXCHANGE
    std::printf("%d", TWO_EXCHANGE);
    for (int k = 2; k <= 5; ++k) std::printf(" %d", repairs::normalization(k));
    std::putchar('\n');
#endif
    starting::supports();
    repairs::write_events();
}
#endif
