// Avoiding rooted triples in partitions of 33 ordinary vertices.
// The written argument and the replay command are in avoidance.md.
#include <algorithm>
#include <cassert>
#include <cstdio>

#ifdef NDEBUG
#error "Keep assertions enabled."
#endif

using std::max;
using std::min;
using I = long long;
constexpr I scale = 100000000;
constexpr I inf = 1000000000000LL;

I down(I x, I y) {
    assert(y > 0);
    return x / y - (x % y < 0);
}
I up(I x, I y) { return -down(-x, y); }

I choose(int q, int k) {
    if (k < 0 || q < k) return 0;
    I v = 1;
    for (int i = 1; i <= k; ++i) v = v * (q - i + 1) / i;
    return v;
}
int pairs(int q) { return q * (q - 1) / 2; }
int triples(int q) { return pairs(q) * (q - 2) / 3; }
int labels(int q) { return 528 - 3 * q * (33 - q) / 2; }

// Lower convex envelope, with integer abscissae added in increasing order.
struct Hull {
    I x[529], y[529];
    int count = 0;
    void add(I a, I b) {
        while (count >= 2) {
            int j = count - 1;
            if ((y[j] - y[j - 1]) * (a - x[j]) < (b - y[j]) * (x[j] - x[j - 1]))
                break;
            --count;
        }
        x[count] = a;
        y[count++] = b;
    }

    // Minimum over the interval [lo/den,hi/den], rounded down.
    I minimum(I lo, I hi, I den) const {
        if (!count) return inf;
        lo = max(lo, den * x[0]);
        hi = min(hi, den * x[count - 1]);
        if (hi < lo) return inf;
        for (int j = 1; j < count; ++j) {
            if (x[j] * den < lo) continue;
            if (y[j] < y[j - 1] && x[j] * den < hi) continue;
            I z = y[j] < y[j - 1] ? hi : max(lo, x[j - 1] * den);
            return y[j - 1] + down((z - den * x[j - 1]) * (y[j] - y[j - 1]),
                                   den * (x[j] - x[j - 1]));
        }
        return y[count - 1];
    }
};

struct Table {
    int first, last;
    I value[529];
};

int m; // number of distinct forbidden triples

#ifdef PATH_COUNTS
#include "path-bounds.h"
#endif

// Optional lower bound on ordered disjoint pairs and root-mate constraint.
// Both are applied at this level only.
Table avoid(int q, int j, bool upper, I extra = 0, bool rooted = false) {
    Table a{};
    if (!q) {
        a.value[0] = upper ? up(scale, j) : down(scale, j);
        return a;
    }
    Table b = avoid(q - 3, j + 1, !upper);
    int p = 33 - q, c = labels(q);
    int lost = 528 - m, spare = 3 * m - 528;
    a.first = max({0, (c - pairs(p) + 2) / 3, c - lost - min(pairs(p), triples(p))});
    if (rooted && q % 2) a.first = max(a.first, q / 2);
    a.last = min({m - (528 - c + 2) / 3, pairs(q), triples(q), c, (c + spare) / 3});
    int r = max({0, q - 17, 3 * (q - 17) - lost});
    int s = min(3 * (q - 1) / 2, pairs(q - 1));
    s = min(s, (3 * (q - 1) / 2 + spare) / 3);
    for (int h = a.first; h <= a.last; ++h) {
        if (h == 0) {
#ifdef PATH_COUNTS
            if (improved && upper && rooted && q >= 12) path_store(q, 0, 0, 0, Hull{});
#endif
            a.value[h] = upper ? up(scale, max(1, j)) : down(scale, max(1, j));
            continue;
        }
        a.value[h] = -1; // infeasible unless a child distribution is possible
        int first = max({b.first, h - 3 * s + 2, h - 136});
        int last = min({b.last, h - 1, h - 3 * r + 8});
        I lo = max(extra, I(h) * first), hi = h * last;
        if (q >= 6) {
            int y = max({h, 3 * h - spare, c - pairs(p)});
            int t = 12 * h - 3 * y;
            I base = h * (h - 1);
#ifdef PATH_COUNTS
            if (improved) lo = max(lo, path_lower(q, h, r, s));
#endif
            lo = max(lo, base - down(18LL * h * h + (q - 6) * (q - 1) * t,
                                    4 * (q - 1)));
            if (rooted && q % 2) hi = min(hi, 1LL * (h - q / 2) * (h + q / 2 - 5));
            hi = min(hi, base + t - up(9LL * h * h, q));
            hi = min(hi, h * (q - 5) +
                     down(1LL * h * h * (triples(q - 3) - (q - 5)), triples(q)));
        }
        lo = 2 * up(lo, 2);
        hi = 2 * down(hi, 2);
        if (lo > hi) continue;
        Hull f;
        for (int t = first; t <= last; ++t)
            if (b.value[t] >= 0) f.add(t, upper ? b.value[t] : -b.value[t]);
#ifdef PATH_COUNTS
        if (improved && upper && rooted && q >= 12) path_store(q, h, lo, hi, f);
#endif
        I bound = f.minimum(lo, hi, h);
        if (bound == inf) continue;
        int d = pairs(q - 1);
        I value = upper ? up(scale * d - h * bound, d * max(1, j))
                        : down(scale * d + h * bound, d * max(1, j));
        a.value[h] = std::clamp(value, 0LL, scale);
    }
    return a;
}

#ifdef COST_ONE
I corrected(int, const Table&, const Table&, I, I, int, int);
#endif

// Contribution of the coloured cuts of k triples to E[Y 1_Z].
I cuts(int k) {
    int q = 3 * k, b = q / 2;
#ifdef COST_ONE
    Table x = avoid(q, 0, true, 0, true), y = avoid(33 - q, 0, true, 0, true);
#else
    Table x = avoid(q, 0, true), y = avoid(33 - q, 0, true);
#endif
    I n = 33 * choose(16, b), left = 0, right = 0;
    for (int u = 0; u <= 1; ++u)
        for (int i = 0; i <= 1; ++i) {
            int d = 3 - u - i;
            int frequency = u && i ? 528 : (!u && !i ? 27 * m + 528 : 3 * m - 528);
            if (!u || k % 2) left += frequency * choose(16 - d, b - d);
            if (!u || !(k % 2)) right += frequency * choose(16 - d, b);
        }

    int lo = labels(q) - (528 - m);
    int hi = min(labels(q), (labels(q) + 3 * m - 528) / 3);
    if (k % 2) x.first = max(x.first, b);
    if (k == 2) x.last = min(x.last, 12);

    // Each trial is a valid upper bound. Success does not require optimality.
    auto price = [&](I slope) {
        Hull f;
        for (int h = x.first; h <= x.last; ++h) {
            if (x.value[h] < 0) continue;
            I v = -inf;
            for (int t = max(y.first, lo - h); t <= min(y.last, hi - h); ++t)
                if (y.value[t] >= 0)
                    v = max(v, up(x.value[h] * y.value[t], scale) + slope * t);
            if (v > -inf) f.add(h, -v);
        }
        I term = f.minimum(left, left, n);
        assert(term != inf);
        return -term - down(slope * right, n);
    };
    I low = 0, high = scale / 100;
    while (low < high) {
        I middle = (low + high) / 2;
        if (price(middle) <= price(middle + 1)) high = middle;
        else low = middle + 1;
    }
    I value = price(low);
#ifdef COST_ONE
    value = min(value, corrected(k, x, y, left, right, lo, hi));
#endif
    assert(0 <= value && value <= scale);
    return up(value * n * choose(11, k), choose(33, q));
}

#ifndef COST_ONE
int main() {
    I least = scale;
    int arg = 0;
    for (m = 176; m <= 528; ++m) {
        I z = avoid(33, 0, false).value[m];
        assert(0 <= z && z <= scale);
        I gap = 2 * z;
        for (int k = 2; k <= 5; ++k) gap -= cuts(k);
        if (gap < least) {
            least = gap;
            arg = m;
        }
        if (m == 176 || m == 311 || m == 528) {
            std::printf("labels <= %d: minimum %lld / %lld at %d\n", m, least, scale, arg);
            I target = m == 176 ? 262620 : m == 311 ? 101610 : 66520;
            assert(least * 1000000 >= target * scale);
        }
    }
}
#endif
