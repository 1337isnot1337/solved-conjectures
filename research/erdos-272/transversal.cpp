// Finite inequalities in TWO-POINTS.md. Compile with g++ -std=c++17 -O3.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using i64 = int64_t;

void require(bool ok) {
    if (!ok) {
        std::fflush(stdout);
        std::fputs("certificate failed\n", stderr);
        std::abort();
    }
}
constexpr int N = 1300, DMAX = 45;
constexpr int P(int x) {
    return x * (x - 1) / 2;
}
constexpr int K(int n, int x) {
    return x * n - P(x + 1);
}
constexpr int goal(int n) {
    return P(n + 1) + 1 + n / 4;
}
constexpr int chain(int s) {
    return s < 2 ? 0 : (s + 2) * (s + 2) / 4 - 3;
}

int rectangle[N + 1][N + 1], tot[N + 1];
int gain_x[DMAX + 1][N + 1];
int increase[N + 1][N + 1], side[N + 1][N + 1], gain[DMAX + 1];
// rectangle[i][j] counts coprime points in [1,i] times [1,j].
// increase[i][j] = G_infty(i,j) in ANCHOR. phi(1) is set to zero.
void grids() {
    constexpr int LIMIT = 5500;
    vector<int> phi(LIMIT + 1), cop(LIMIT + 1), f(LIMIT + 1);
    iota(phi.begin(), phi.end(), 0);
    phi[1] = 0;
    for (int p = 2; p <= LIMIT; ++p)
        if (phi[p] == p)
            for (int t = p; t <= LIMIT; t += p)
                phi[t] -= phi[t] / p;
    for (int i = 1; i <= N; ++i) {
        tot[i] = tot[i - 1] + phi[i];
        vector<int> good(LIMIT + 1, 1);
        for (int p = 2; p <= i; ++p)
            if (i % p == 0 && phi[p] == p - 1)
                for (int t = p; t <= LIMIT; t += p)
                    good[t] = 0;
        for (int j = 1; j <= LIMIT; ++j) {
            cop[j] += good[j];
            f[j] = f[j - 1] + i + 1 - cop[j] - phi[j];
            if (j <= N) rectangle[i][j] = rectangle[i][j - 1] + cop[j];
        }
        int best = f[LIMIT];
        for (int j = LIMIT - 1; j >= 0; --j) {
            if (j <= N) increase[i][j] = max(0, best - f[j] - (j == 0));
            best = max(best, f[j]);
        }
    }
}

// side[x][w] stores J+K_- -m + sum G_infty, with m=x-w.
void sides() {
    for (int w = 0; w <= N; ++w) {
        vector<int> delta(N + 1);
        int j = 0;
        for (int d = 1; d <= w; ++d) {
            int v = 1 + w / d;
            for (int i = 2; i < v; ++i)
                if (d * v % i == 0 && d * v / i <= w && (d * v / i) % d != 0) ++j;
            for (int m = d; m + w <= N; m += d)
                if (gcd(m / d, v) > 1) ++delta[m];
        }
        for (int m = 0; m + w <= N; ++m) {
            j += delta[m];
            int y = j - m;
            for (int d = 1; d <= m;) {
                int i = m / d, l = w / d;
                int e = l ? min(m / i, w / l) : m / i;
                y += (e - d + 1) * increase[i][l];
                d = e + 1;
            }
            side[m + w][w] = y;
        }
    }
}

// Upper envelopes of 10(x+h+W_D)+I, covering all x,h <= N.
void envelope() {
    for (int x = 0; x <= N; ++x) {
        vector<int> hull;
        const int *y = side[x];
        for (int j = 0; j <= x; ++j) {
            while (hull.size() >= 2) {
                int i = hull[hull.size() - 2], k = hull.back();
                if (i64(y[k] - y[i]) * (j - k) > i64(y[j] - y[k]) * (k - i)) break;
                hull.pop_back();
            }
            hull.push_back(j);
        }
        // far[h]=sum_{d>=2} floor(x/d)*ceil(h/d).
        vector<int> far(N + 1);
        for (int d = 2; d <= x; ++d)
            for (int i = 1; i <= N; i += d)
                far[i] += x / d;
        size_t j = 0;
        for (int h = 0; h <= N; ++h) {
            if (h) far[h] += far[h - 1];
            auto value = [&](int w) { return 10 * y[w] + (w + 1) * (h + 1); };
            while (j + 1 < hull.size() && value(hull[j]) <= value(hull[j + 1]))
                ++j;
            int z = value(hull[j]) + 10 * (far[h] - P(x) - P(h) + x + h + max(0, h - 1));
            gain[1] = max(gain[1], z);
            gain_x[1][x] = max(gain_x[1][x], z);
            for (int d = 2; d <= DMAX; ++d) {
                z += 11 * (1 + (x + 1) / d) * (1 + h / d) - 10 * (x / d) * ((h + d - 1) / d);
                gain[d] = max(gain[d], z);
                gain_x[d][x] = max(gain_x[d][x], z);
            }
        }
    }
}

// A family through a point. When all crooked members have size >= t+2,
// their total intrinsic-pair count is >= t times their count minus deficit.
constexpr int T = 18;
int deficit[N + 1][T + 1];
void deficits() {
    for (int t = 2; t <= T; ++t) {
        vector<int> loss(N + 1);
        for (int a = 2; a <= t + 2; ++a)
            for (int b = a + 1; a + b < t + 3 && a * b <= N; ++b)
                if (gcd(a, b) == 1) loss[a * b] += t + 3 - a - b;
        for (int y = 2; y <= N; ++y) {
            int v = max(t, y);
            loss[y] += max(0, t - (v - v / y));
            // g<=t: for g>t and R>=g, 1..g-1 are intrinsic with y.
            // When R<g the negative side supplies at least g-1 pairs.
            int best = t;
            for (int g = 2; g < y && g <= t; ++g) {
                int r = y - g, l = max(t - r, r >= g ? 0 : g), count = 0;
                for (int i = -l; i <= r && count < best; ++i)
                    if (i && gcd(i, y) < g) ++count;
                best = min(best, count);
            }
            loss[y] += t - best;
        }
        for (int y = 2; y <= N; ++y)
            if (loss[y])
                for (int n = y; n <= N; ++n)
                    deficit[n][t] += loss[y] * (n / y);
    }
}

int isolated[N + 1];
void isolation() {
    for (int g = 2; g <= N; ++g) {
        int tau = 0;
        for (int d = 1; d <= g; ++d)
            tau += (g % d == 0);
        int primes = 0;
        for (int p = 2, u = g; p <= u; ++p) {
            if (u % p != 0) continue;
            ++primes;
            while (u % p == 0)
                u /= p;
        }
        for (int n = g; n <= N; ++n)
            isolated[n] += (2 * (tau - 1) + (primes > 1)) * (n / g);
    }
}

// APs with at least k+1 points. All pair prices are in thousandths.
constexpr int weight[] = {1000, 950, 900, 875, 860, 850, 840, 830, 825};
constexpr int W = sizeof(weight) / sizeof(*weight);
int fee[N + 1][T + 1][W];
// bad_fee uses the long APs and primitive bad pairs in HOLES.md.
int bad_fee[N + 1][W];
void fees() {
    for (int b = 0; b < W; ++b) {
        int best = 0;
        vector<int> acc(N + 1);
        for (int v = 2; v <= N; ++v) {
            int scaled = 1000 * (v * v + 2 * v - 5) - weight[b] * (4 * tot[v] - 2);
            if (scaled <= best) continue;
            for (int n = v; n <= N; ++n)
                acc[n] += (n / v) * (scaled - best);
            best = scaled;
        }
        for (int n = 1; n <= N; ++n)
            bad_fee[n][b] = acc[n] / 2 + (1000 - weight[b]) * (n / 2 + n / 4);
    }
    for (int k = 2; k <= T; ++k) {
        vector<int> a(N + 1), e(N + 1);
        for (int s = 1; s <= N; ++s) {
            a[s] = s * s + 2 * max(0, s - k + 1);
            e[s] = 4 * tot[s] + 1;
            for (int i = 1; i <= min(s, k - 2); ++i) {
                int j = min(k - 1 - i, s);
                a[s] -= j;
                e[s] -= rectangle[i][j] - rectangle[i - 1][j];
            }
        }
        for (int b = 0; b < W; ++b) {
            int best = 0;
            vector<int> acc(N + 1);
            for (int s = 1; s <= N; ++s) {
                int z = 1000 * a[s] - weight[b] * e[s];
                if (z <= best) continue;
                for (int n = s; n <= N; ++n)
                    acc[n] += (z - best) * (n / s);
                best = z;
            }
            for (int n = 1; n <= N; ++n)
                fee[n][k][b] = acc[n] / 2;
        }
    }
}

int stock[N + 1][T + 1];
int small(int k) {
    return (k - 1) * k * (k + 1) / 6;
}
void inventories() {
    for (int n = 1; n <= N; ++n) {
        int r = 0;
        for (int d = 1; 2 * d <= n; ++d)
            r += chain(n / d);
        stock[n][2] = r;
        for (int k = 3; k <= T; ++k) {
            for (int d = 1; (k - 1) * d <= n; ++d)
                r -= min(k, n / d + 2 - k);
            stock[n][k] = min(stock[n][k - 1], r + small(k));
        }
    }
}

struct Band {
    int n, a, k;
    int xmin, xmax, cmin, cmax, cost = 0, need = 0;
    // X is the number of crooked members through p. All but <= n-1
    // of these miss q. The quantity c counts crooked members missing p.
    int expense(int t, bool p) const {
        int z = deficit[n][t];
        if (t == 2) z = min(z, n / 2 + n / 4);
        return z + (p ? (t - 1) * (n - 1) : 0);
    }
    int cap(int width) const {
        int out = min(cmax, (width + isolated[n]) / (a - 2));
        for (int t = 1; t <= min(T, a - 2); ++t)
            out = min(out, (width + expense(t, false)) / t);
        return out;
    }
    // Upper bound for a pairwise intersection among the avoiders.
    int threshold() const {
        int s = n;
        for (int l : {2, 6, 12, 60}) {
            int j = l == 2 ? 2 : l == 6 ? 3 : l == 12 ? 4 : 5;
            s = min(s, max(2 * l, 1 + n / (j + 1)));
        }
        return s;
    }
    // An upper bound on c+X-wL_p. For the hole form, maximize
    // c+(1-w)T instead, where T counts transversal pairs of avoiders.
    int restricted(int w, bool holes = false) const {
        require(w >= 500);
        int s = threshold();
        int b = holes ? 0 : n / 2 + n / 4;
        int t0 = min(xmax, K(n, s) + (n - s) * (n - s) / 4 + b);
        if (k > 2) return 1000 * cmax + (1000 - w) * min(t0, n - 1 + b);
        int base = n - 1 + b;
        int slope = min(a - 1, (P(n - 1) + isolated[n] + 2 * n + 2 * n - 5) / (2 * (n - 2)));
        int cut = 2 * n - 4 - (t0 - base) / slope;
        auto fn = [&](int c) {
            int top = c < n ? t0 : base + slope * (2 * n - 4 - c);
            return 1000 * c + (1000 - w) * min(t0, top);
        };
        return max({fn(cmax), fn(min(cmax, n - 1)), fn(min(cmax, max(n, cut))),
                    fn(min(cmax, max(0, cut - 1)))});
    }
    // Upper bound on c+I, clipped at the target.
    int other_endpoint() const {
        int high = goal(n);
        for (int j = 0; j < W; ++j) {
            int w = weight[j];
            int f = fee[n][min(T, a - 1)][j] + w * P(n - 1);
            for (int t = 1; t <= min(T, a - 2); ++t) {
                i64 v = f + w * expense(t, false) + i64(1000 - w * t) * (t == 1 ? cmax : cmin);
                high = min(high, int(v / 1000));
            }
        }
        return high;
    }
    bool prepare() {
        if (k >= a) return false;
        cmax = min(cmax, K(n - 1, a - 1));
        int next = cap(P(n - 1));
        cost = goal(n) - stock[n][k];
        int s = threshold();
        if (2 * a > n + s) return false;
        int t0 = min(xmax, K(n, s) + (n - s) * (n - s) / 4 + n / 2 + n / 4);
        for (int round = 0; round < 4; ++round) {
            cmax = next;
            xmin = max({(cost + 1) / 2, cost - cmax, cmin});
            if (xmin > xmax || cmax < cmin) return false;
            need = 0;
            for (int b = 0; b < W; ++b) {
                int w = weight[b];
                i64 u = (1000 - w) * t0;
                for (int t = 2; t <= k - 1; ++t)
                    u = min(u, w * expense(t, true) - i64(t * w - 1000) * xmin);
                i64 pay = u + min(fee[n][2][b], fee[n][k][b] + 1000 * small(k));
                if (w * P(n) + pay < 0) return false;
                int bound = int((w * P(n) + pay) / 1000);
                need = max(need, goal(n) - cmax - bound);
                if (n <= 125) {
                    int rhs = w * P(n) + bad_fee[n][b] + restricted(w, true);
                    need = max(need, goal(n) - rhs / 1000);
                }
                if (k == 2) {
                    int high = restricted(w);
                    need = max(need, goal(n) - (w * P(n) + fee[n][2][b] + high) / 1000);
                }
            }
            int width = 0;
            for (int b = 0; b < W; ++b)
                width = max(width,
                            (1000 * need - fee[n][min(T, a - 1)][b] + weight[b] - 1) / weight[b]);
            if (width > P(n - 1)) return false;
            next = cap(P(n - 1) - width);
            if (next >= cmax) break;
        }
        return true;
    }
};

// Ordinary intervals: for a fixed sum s of actual extents, use the
// covered-pair budget on all (not only coprime) pairs.
constexpr int SMALL = 300;
int other[SMALL + 1][T + 1];
void ordinary_stock() {
    for (int n = 2; n <= SMALL; ++n) {
        int r = stock[n][2] - chain(n);
        other[n][2] = r;
        for (int k = 3; k <= T; ++k) {
            for (int d = 2; d * (k - 1) <= n; ++d)
                r -= min(k, n / d + 2 - k);
            other[n][k] = min(other[n][k - 1], r + small(k));
        }
    }
}

// Upper bound on X minus uncovered pairs for chosen extents of sum s.
// Every unit of X beyond the largest allowed by the available width
// costs at least one missing label in the ordinary rectangle.
int rooted(const Band &b, int s) {
    const int n = b.n, lo = b.xmin, width = P(n) - P(s);
    int ans = b.xmax;
    for (int t = 1; t <= b.k - 1; ++t) {
        int free = width + b.expense(t, true);
        ans = min(ans, free < t * lo ? free - (t - 1) * lo : free / t);
    }
    return ans;
}

bool zero_ordinary(const Band &b) {
    if (b.n > SMALL) return true;
    int v = b.xmax;
    for (int s = 2; s <= b.n; ++s)
        v = max(v, rooted(b, s) + chain(s));
    return v + b.cmax + other[b.n][min(b.a - 1, b.k)] >= goal(b.n);
}

// All crossing avoiders use steps divisible by one of the selected
// prime powers. Only the two smallest prime powers are used here.
bool cross(const Band &b) {
    const int n = b.n;
    if (b.need == 0) return zero_ordinary(b);
    int D = n / (b.a - 1);
    require(D <= DMAX);
    if (D == 1 || !zero_ordinary(b)) return false;
    int stock_d[DMAX + 2]{}, tail[DMAX + 2]{};
    for (int d = D; d >= 2; --d) {
        int s = n / d;
        int j = min((s + 3) / 2, s + 1);
        int v = 0;
        if (j >= b.a) v += P(j) - P(b.a - 1);
        int l = max(j + 1, b.a);
        if (l <= s + 1) v += P(s + 3 - l);
        stock_d[d] = v;
        tail[d] = v + tail[d + 1];
    }
    if (tail[2] < b.need) return false;
    int g[W];
    for (int j = 0; j < W; ++j)
        g[j] = weight[j] * P(n) + min(fee[n][2][j], fee[n][b.k][j] + 1000 * small(b.k)) +
               (1000 - weight[j]) * b.xmax;
    for (int q = 2; q <= D; ++q) {
        if (tail[q] < b.need) break;
        int fixed = stock_d[q], v = P(n / q - 1);
        for (int r = q + 1; r <= D + 1; ++r) {
            int avail = fixed + tail[r];
            if (avail < b.need) break;
            if (r <= D && r % q == 0) fixed += stock_d[r];
            if (r <= D && gcd(q, r) > 1) continue;
            int res = v;
            if (r <= D) res = max(v, v + P(n / r - 1) - P(n / (q * r)));
            bool ok = true;
            for (int j = 0; j < W; ++j)
                if (g[j] - weight[j] * res < 1000 * (goal(n) - b.cmax - avail)) {
                    ok = false;
                    break;
                }
            if (ok) return true;
        }
    }
    return false;
}

int far_term[SMALL + 1][SMALL + 1];
int suffix[SMALL + 1][SMALL + 1];
// The diagonal cut of an endpoint rectangle.
int tri(int n) {
    return n < 2 ? 0 : P(n);
}
int corner(int rows, int cols, int top) {
    return tri(top + 2) - tri(top + 2 - rows) - tri(top + 2 - cols) + tri(top + 2 - rows - cols);
}
void prelim() {
    for (int x = 0; x <= SMALL; ++x) {
        suffix[x][x] = side[x][x];
        for (int w = x - 1; w >= 0; --w)
            suffix[x][w] = max(suffix[x][w + 1], side[x][w]);
        for (int h = 0; h + x <= SMALL; ++h)
            for (int d = 2; d <= x; ++d)
                far_term[x][h] += (x / d) * ((h + d - 1) / d);
    }
}
int rootbound(const Band &b, int v) {
    int ans = 0;
    for (int j = 0; j < W; ++j) {
        int z = min(fee[b.n][2][j], fee[b.n][b.k][j] + 1000 * small(b.k));
        int p = weight[j] * (P(b.n) - v) + (1000 - weight[j]) * b.xmax + z;
        ans = max(ans, goal(b.n) - b.cmax - p / 1000);
    }
    return ans;
}
// Functions F_k and X_d of ANCHOR.md, section 6.
int F(int k, int j) {
    return (k + 1) * j - rectangle[k][j] - tot[j];
}
int extra(int d, int m, int w, int u, int M) {
    int k = m / d, l = w / d, j = u / d, z = M / d;
    int g = 0;
    for (int v = l + 1; v <= j; ++v)
        g = max(g, F(k, v) - F(k, l) - (l == 0));
    if (j > 0)
        for (int v = max(j + 1, 2); v <= z; ++v)
            g += (rectangle[j][v] - rectangle[j][v - 1] == rectangle[l][v] - rectangle[l][v - 1]);
    if (d > 1) g += k * (z - j);
    return g;
}
// Delta in the bound on APs through p forced to end at least t.
constexpr int EDGE = 124;
constexpr int W2[] = {500, 600, 700, 750, 800, 825};
int reach[6][EDGE][EDGE][EDGE];
// Cache the maximum over all i<=m and j<=M. Store value+1 so
// that zero in the table signifies a value not yet computed.
int raw(int b, int m, int M, int l) {
    if (M <= l) return 0;
    int &ans = reach[b][m][M][l];
    if (!ans) {
        int val =
            1000 * ((m + 1) * (M - l) - (l == 0)) - W2[b] * (tot[m] + tot[M] + rectangle[m][M]);
        ans = 1 + max({val, m ? raw(b, m - 1, M, l) : 0, raw(b, m, M - 1, l)});
    }
    return ans - 1;
}
struct Local {
    Band b;
    int minord[SMALL + 1]{}, value[SMALL + 1]{};
    int boundq = 0;
    int wx = 0, wt = 0, wh = 0;
    bool one(int x, int t, int h) {
        int n = b.n, a = b.a, D = n / (a - 1), w = t - 1, m = x - w, M = n - m, u = M - h;
        int needval = n + n / 4 - b.cmax;
        int io = corner(t, h + 1, M - a);
        if (minord[t] < 0) {
            int best = b.xmax;
            for (int s = max(t, 2); s <= n; ++s)
                best = max(best, value[s] + (s + 2 - t) * (s + 2 - t) / 4 - (t == 1));
            minord[t] = max(0, goal(n) - best - b.cmax - other[n][min(b.k, a - 1)]);
        }
        if (io < minord[t]) return false;
        int all = io, aligned = io, best = -1000000;
        int A[DMAX + 1], B[DMAX + 1];
        for (int d = 2; d <= D; ++d) {
            A[d] = corner(t / d, M / d - (u - 1) / d, M / d - a);
            B[d] = corner(1 + (x + 1) / d, 1 + h / d, n / d + 1 - a);
            all += B[d];
            aligned += A[d];
        }
        if (all < b.need) return false;
        // At an unaligned step the p and q progressions cannot coexist.
        int total = b.xmax + b.cmax + io, rr = 0;
        for (int d = 1; 2 * d <= n; ++d) {
            int count = (1 + m / d) * (M / d - w / d) - (w < d && d <= M);
            rr += count;
            total += (d == 1 || d > D) ? count : max(count + A[d], B[d]);
        }
        if (total < goal(n)) return false;
        if (!boundq) boundq = b.other_endpoint();
        if (rr + b.xmax + boundq < goal(n)) return false;
        int prev = all;
        if (aligned < max(b.need, rootbound(b, 0))) {
            for (int d = 2; d <= D; ++d) {
                if (B[d] && prev >= max(b.need, rootbound(b, P(m / d + M / d)))) {
                    best = 1;
                    break;
                }
                prev -= B[d] - A[d];
            }
            if (best < 0) return false;
        }
        // Replace G_infty by the actual endpoint bound at each step.
        int net = side[x][w] + x + h - P(x) - P(h);
        for (int d = 1; d <= max(x, D); ++d) {
            int g = extra(d, m, w, u, M);
            net -= increase[m / d][w / d];
            net += (d > 1 && d <= D) ? max(A[d] + g, B[d]) : g;
        }
        if (net < needval) return false;
        if (n < EDGE)
            for (int j = 0; j < 6; ++j) {
                int extra = 0;
                for (int d = 1; 2 * d <= n; ++d) {
                    int F = raw(j, m / d, M / d, w / d);
                    extra += (d > D || d == 1) ? F : max(F + 1000 * A[d], 1000 * B[d]);
                }
                if (W2[j] * P(n) + b.restricted(W2[j]) + extra + 1000 * io < 1000 * goal(n))
                    return false;
            }
        if (n < EDGE) {
            // For the smaller sizes, enforce one common value of q.
            bool possible = false;
            for (int q = t; q <= u && !possible; ++q) {
                int cap[DMAX + 1]{}, total = rr + io, posnet = net, allq = io;
                for (int d = 2; d <= D; ++d) {
                    int g = extra(d, m, w, u, M);
                    posnet -= max(A[d] + g, B[d]);
                    if (q % d == 0) {
                        cap[d] = A[d];
                        posnet += A[d] + g;
                        total += A[d];
                    } else {
                        int first = -m + (q + m) % d, last = q + (M - q) / d * d;
                        if (first <= t && last >= u)
                            cap[d] = corner(1 + (t - first) / d, 1 + (last - u) / d,
                                            1 + (last - first) / d - a);
                        posnet += max(g, cap[d]);
                        int rc = (1 + m / d) * (M / d - w / d) - (w < d && d <= M);
                        total += max(0, cap[d] - rc);
                    }
                    allq += cap[d];
                }
                // Every shared crooked member has an exterior point if
                // there is an ordinary interval through both roots.
                // The multiplicity is at most max(1,tau(q)-1).
                int factor = 1;
                for (int z = 2; z * z <= q; ++z)
                    if (q % z == 0) {
                        ++factor;
                        if (z * z != q) ++factor;
                    }
                int width = min(m + 1, M - q + 1);
                int available = (m + 1) * (M - q + 1) - (q == 1);
                int saving = min({n - 1, available, (n - 1) * width / (2 * factor)});
                total -= saving;
                if (posnet < needval || allq < b.need || total + b.xmax + b.cmax < goal(n))
                    continue;
                int firstneed = b.need;
                bool plausible = false;
                for (int d = 2; d <= D; ++d)
                    if (q % d && cap[d]) {
                        if (allq >= max(firstneed, rootbound(b, P(m / d + M / d))))
                            plausible = true;
                        allq -= cap[d];
                    }
                if (!plausible && allq < max(firstneed, rootbound(b, 0))) continue;
                possible = true;
                for (int j = 0; j < 6; ++j) {
                    int sum = 1000 * io;
                    for (int d = 1; 2 * d <= n; ++d) {
                        int f = raw(j, m / d, M / d, w / d);
                        if (d == 1 || d > D)
                            sum += f;
                        else
                            sum += (q % d == 0 ? f + 1000 * cap[d] : max(f, 1000 * cap[d]));
                    }
                    if (W2[j] * P(n) + b.restricted(W2[j]) + sum < 1000 * goal(n)) {
                        possible = false;
                        break;
                    }
                }
            }
            if (!possible) return false;
        }
        wx = x;
        wt = t;
        wh = h;
        return true;
    }
    bool examine() {
        const int n = b.n, a = b.a, D = n / (a - 1), limit = n + n / 4 - b.cmax;
        if (gain[D] < 10 * limit + b.need) return false;
        require(n <= SMALL);
        for (int i = 0; i <= n; ++i) {
            value[i] = rooted(b, i);
            minord[i] = -1;
        }
        for (int x = 0; x <= n - a; ++x) {
            if (gain_x[D][x] < 10 * limit + b.need) continue;
            int hmax = min(n - x - 1, n - a);
            for (int h = 0; h <= hmax; ++h) {
                int add = 0, base = x + h - P(x) - P(h) + max(0, h - 1) + far_term[x][h];
                for (int d = 2; d <= D; ++d) {
                    add += (1 + (x + 1) / d) * (1 + h / d);
                    base -= (x / d) * ((h + d - 1) / d);
                }
                int wmin = max(0, (b.need - add + h) / (h + 1) - 1);
                if (wmin > x || base + add + suffix[x][wmin] < limit) continue;
                for (int w = wmin; w <= x; ++w)
                    if (base + add + side[x][w] >= limit && one(x, w + 1, h)) return true;
            }
        }
        return false;
    }
};
// The last 91 rational inequalities of the crossing argument.
// All divisions in this function round the final bound upwards.
void crossing_tail() {
    constexpr i64 scale = 100000000;
    auto up = [](i64 v) { return (scale + v - 1) / v; };
    auto lower = [&](int q) { return scale / (2 * q * q) - up(520 * q); };
    i64 peak = 0;
    for (int u = 2; u <= 14; ++u)
        for (int v = u + 1; v <= 15; ++v) {
            i64 y = lower(u);
            if (v <= 14) y += lower(v) - up(2 * u * u * v * v);
            i64 val = -33 * y;
            for (int d = 2; d <= 14; ++d)
                if (d % u == 0 || d >= v) val += 40 * (up(4 * d * d) + up(2600 * d));
            require(val * 1000 < 15 * 40 * scale);
            peak = max(peak, val);
        }
    printf("Crossing tail: 91 profiles, upper numerator %lld over %lld\n", (long long)peak,
           (long long)(40 * scale));
}

// Bounds for one range of c. A true return value means an exclusion
// still needs to be proved. This is never accepted as a certificate.
int coarse = 0, fine = 0, crossing = 0, lateral = 0, largest = 0;
bool unresolved(Band b, bool refinement) {
    if (!b.prepare()) return false;
    if (refinement)
        ++fine;
    else
        ++coarse;
    int d = b.n / (b.a - 1);
    require(d <= DMAX);
    largest = max(largest, d);
    if (cross(b)) {
        ++crossing;
        if (refinement)
            printf("Unresolved crossing: n=%d a=%d k=%d c=%d..%d\n", b.n, b.a, b.k, b.cmin, b.cmax);
        return true;
    }
    if (gain[d] < 10 * (b.n + b.n / 4 - b.cmax) + b.need) return false;
    require(b.n <= SMALL);
    ++lateral;
    Local z{b};
    if (!z.examine()) return false;
    if (refinement)
        printf("Unresolved side: n=%d a=%d k=%d c=%d..%d x=%d t=%d h=%d\n", b.n, b.a, b.k, b.cmin,
               b.cmax, z.wx, z.wt, z.wh);
    return true;
}

#ifndef ERDOS272_INCLUDE
int main() {
    crossing_tail();
    grids();
    sides();
    envelope();
    printf("One-sided maximum at D=14: %d\n", gain[14]);
    require(gain[14] == 2214);
    isolation();
    deficits();
    fees();
    inventories();
    ordinary_stock();
    prelim();

    int refined = 0;
    for (int n = 51; n < N; ++n) {
        for (int a = 3; a <= n; ++a) {
            int xmax = K(n, a);
            int cap = min(K(n - 1, a - 1), (n - 1) * (n - 2) / (a - 1));
            if (cap + xmax + stock[n][2] < goal(n)) continue;
            for (int k = 2; k <= min(T, a - 1); ++k) {
                int lo = k == 2 ? 0 : K(n - 1, k - 1) + 1;
                if (lo > cap) break;
                int hi = k == T ? cap : min(cap, K(n - 1, k));
                Band b{n, a, k, 0, xmax, lo, hi};
                if (!unresolved(b, false)) continue;
                ++refined;
                for (int c = lo; c <= hi; c += 3) {
                    b.cmin = c;
                    b.cmax = min(c + 2, hi);
                    require(!unresolved(b, true));
                }
            }
        }
    }
    printf("n=51..1299: %d initial and %d refined ranges past the first bounds\n", coarse, fine);
    printf("Maximum step limit %d, %d ranges subdivided, %d crossing and %d positional referrals\n",
           largest, refined, crossing, lateral);
    puts("No surviving range.");
}
#endif
