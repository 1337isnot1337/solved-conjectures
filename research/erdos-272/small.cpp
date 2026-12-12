// Finite check for SMALL.md. Compile with g++ -O3 -std=c++17 small.cpp.
// No input, floating point, saved cases or external solver.
#define ERDOS272_INCLUDE
#include "transversal.cpp"
#include <array>
#include <climits>
#include <memory>
#include <unordered_map>

namespace pair_check {

// [0,n] has n+1 points. P-only and Q-only mean containing exactly that root.
// The minima on the Q-only and P-only sides are a+1 and b+1 respectively.
// b=B_CAP allows any larger minimum too. All local prices are in units of 1/20.
constexpr int L = 50, E = L + 1, DEN = 20;

constexpr int B_CAP = 9;
int gap_cost(int n, int t) {
    return min(deficit[n][t], t == 2 ? n / 2 + n / 4 : INT_MAX);
}
// CONTACTS.md, uniform version. Each exclusive ground has n points.
int degree_limit(int n, int alpha) {
    int allowance = alpha * 3 > n ? 0 : n >= 36 ? 2 : n >= 18 ? 1 : 0;
    return n - max(2, alpha - allowance);
}
int contact(int n, int a, int b) {
    int v = degree_limit(n, b);
    a = min(a, v);
    // In this range at most two contacts can have the exceptional distance six.
    return v * a - P(a) - (n >= 18 && n < 24 && b >= 3 && 3 * b <= n && a >= 3);
}
struct TripleBound {
    int number, degree;
};
// b+1 is the minimum on this side and a+1 on the other side.
// "wide" allows any other minimum >= a+1.
TripleBound triples(int n, int a, int b, int v, bool wide = false) {
    if (b > 2 || v > contact(n, 2, a))
        return {0, 0};
    int m = wide ? n - 1 : a, hi = degree_limit(n, a), d = n - 2;
    if (v >= hi + 2)
        d += hi - v;
    int k = min({K(n - 1, m), m * d, (n - 1) * d / 2});
    if (v >= n)
        k = min(k, d * (P(n - 1) + isolated[n] + v) / (2 * hi));
    return {k, d};
}
int intrinsic(int n, int u, int b, int k) {
    int z = max(u, (b - 1) * u - isolated[n]);
    for (int t = 2; t <= min(T, b - 1); t++)
        z = max(z, t * u - gap_cost(n, t));
    return max(z, 2 * u - k - n / 2 - n / 4);
}
int max_count(int n, int alpha, int beta) {
    return min(contact(n, alpha, beta), (n - 1) * degree_limit(n, beta) / beta);
}

int strengthening[E][E][E];
// Deficits for all prices t, for a specified minimum size a+1.
void strengthen(int n, int a) {
    int histogram[E]{};
    for (int x = 2; x * x < n; x++)
        for (int y = x + 1; x * y <= n; y++)
            if (gcd(x, y) == 1) {
                for (int z = x * y; z <= n; z += x * y)
                    histogram[max(x + y - 3, a - 1 - n / z)] += 1 + (2 * z <= n);
            }
    for (int y = 2; y <= n; y++) {
        for (int sign = 0; sign < 2; sign++) {
            int best = a - 1;
            // sign 0 corresponds to R=0, sign 1 to R>0.
            for (int r = sign; r <= y - 2 && (r == 0 || sign); r++) {
                int gap = y - r;
                int left = max(a - 1 - r, r < gap ? gap : 0);
                int count = 0;
                for (int i = -left; i <= r; i++)
                    if (i) {
                        int d = gcd(i, y);
                        count += d < gap || (r + 1) % d == 0;
                    }
                best = min(best, count);
            }
            histogram[best] += min(n / y, 2 * (n / a));
        }
    }
    for (int t = 1; t < a; t++)
        for (int i = 1; i < t; i++)
            strengthening[n][a][t] += histogram[i] * (t - i);
}
int lower(int n, int a, int v) {
    int bound = v;
    for (int t = 2; t < a; t++)
        bound = max(bound, t * v - strengthening[n][a][t]);
    return bound;
}

// Section 4. Charge ordinary intervals at both roots. The other steps use
// an unweighted count. Each rate pair sums to at most DEN.
constexpr pair<int, int> rates[] = {{0, 0},  {10, 10}, {10, 0}, {0, 10}, {5, 5},  {7, 3},
                                    {3, 7},  {5, 0},   {0, 5},  {10, 5}, {5, 10}, {3, 3},
                                    {15, 0}, {0, 15},  {20, 0}, {0, 20}};
constexpr int RATE = sizeof(rates) / sizeof(*rates);
int axis_cost[E], width[E];
void init_intervals() {
    for (int i = 1; i <= L; i++) {
        axis_cost[i] = P(i) - i / 2;
        int z = i, s = 0;
        for (int p = 2; p <= z; p++)
            if (z % p == 0) {
                ++s;
                while (z % p == 0)
                    z /= p;
            }
        width[i] = s <= 1 ? 1 : s == 2 && i != 36 ? 2 : 3;
    }
}
struct Ordinary {
    int size[RATE]{};
    // rows[i] bounds the wing when shared intervals reach i places
    // outwards. The return value handles no shared ordinary interval.
    int wing(int m, int r, int t, int a, int w, int *rows) {
        auto mix = [&](int i, int j) { return i ? j - (i <= j) : 0; };
        int alt = 0;
        for (int j = t; j < r; j++) {
            int sum = 0;
            for (int i = 0; i <= m; i++) {
                int z = DEN * max(0, j + 1 - max(t, a - i));
                sum += max(-w * mix(i, t), z - w * mix(i, j));
                alt = max(alt, sum - w * (axis_cost[i] + axis_cost[j]));
            }
        }
        int cur = 0;
        for (int i = 0; i <= m; i++) {
            int z = DEN * max(0, r - max(t, a - i));
            cur += z - w * mix(i, r);
            rows[i] = cur;
        }
        // Maximize over actual outward extent, including same-side cost.
        int cap = -w * axis_cost[m];
        for (int i = m; i >= 0; i--) {
            rows[i] += cap;
            int z = DEN * max(0, r - max(t, a - i));
            if (i)
                cap = max(-w * axis_cost[i - 1], cap + max(-w * mix(i, t), z - w * mix(i, r - 1)));
        }
        return alt;
    }
    void fill(int n, int m, int r, int t, int a, int b, int tail) {
        int h = n - m - r;
        for (int k = 0; k < RATE; k++) {
            auto [x, y] = rates[k];
            int u[E], v[E], prev[E]{};
            int best = wing(m, r, t, b, x, u) + wing(h, r, r - t, a, y, v);
            for (int i = 0; i <= m; i++) {
                // Prefix sums of the net charges for the shared rectangle.
                int cur = 0;
                for (int j = 0; j <= h; j++) {
                    cur += i == 0 && j == 0 && r == 1 ? 0 : DEN;
                    if (i && j)
                        cur -= x * (i != r + j) + y * (j != r + i);
                    prev[j] += cur;
                    int reduction = max(0, n - 1 - (h + m - i - j) * width[r]);
                    int full = u[i] + v[j] + prev[j] - x * axis_cost[r + j] - y * axis_cost[r + i] -
                               (DEN - x - y) * reduction;
                    best = max(best, full);
                }
            }
            size[k] = best + DEN * tail - x * (m / 2 + (r + h) / 2 + min(m, r + h)) -
                      y * (h / 2 + (r + m) / 2 + min(h, r + m));
        }
    }
    bool ok(int n, int u, int v, int p, int q) const {
        int z = DEN * (goal(n) - u - v - n + 1);
        for (int k = 0; k < RATE; k++) {
            auto [x, y] = rates[k];
            if (size[k] + x * (P(n) - p - n + 1) + y * (P(n) - q - n + 1) < z)
                return false;
        }
        return true;
    }
};

// Section 3. Primitive bad pairs. The first index of mixed is fixed,
// the second is an inclusive upper bound. axes counts pairs on one side.
constexpr int levels[] = {0, 6, 10, 12, 14, 16, 17, 18, 20}, J = sizeof(levels) / sizeof(*levels);
int mixed[E][E], axes[E];
void init_primitive() {
    for (int i = 1; i < E; i++) {
        for (int j = 1; j < E; j++)
            mixed[i][j] = mixed[i][j - 1] + (gcd(i, j) == 1 && (i > 1 || j > 1));
        axes[i] = axes[i - 1] + (i > 2 ? mixed[i][i - 1] : 0);
    }
}
struct Direction {
    int n, Pbad;
    // At step d, Q[d] is the number of Q-only slots and F[d] is a
    // vector of upper bounds for the priced APs containing P.
    int Q[E]{}, F[E][J]{};
    int V[J]{}, both[J]{}, other = 0;
    int bad(int m, int M) {
        return P(m + M) - m / 2 - M / 2 - min(m, M);
    }
    Direction(int n, int m, int r, int t, int alpha, int beta) : n(n) {
        int M = n - m;
        Pbad = bad(m, M);
        int D = n / 2;
        for (int d = 1; d <= D; d++) {
            int l = m / d, h = M / d, u = (t + d - 1) / d;
            int start = (r - t + d - 1) / d, c = r % d ? (m + r) / d : r / d - 1;
            for (int i = 0; i <= (M - r) / d; i++)
                Q[d] += max(0, c + 1 - max(start, alpha - i));
            other += Q[d];
            int B[E]{};
            for (int i = 0; i <= l; i++)
                B[i] = max({u, 2 - i, r % d ? beta - i : min(r / d, beta - i)});
            for (int b = B[l]; b <= h; b++) {
                int s[J]{};
                for (int i = 0; i <= l; i++) {
                    int add = DEN * max(0, b + 1 - B[i]), act = mixed[i][b];
                    int absent = mixed[i][u];
                    for (int k = 0; k < J; k++) {
                        int w = levels[k];
                        s[k] += max(-w * absent, add - w * act);
                        if (B[i] <= b)
                            F[d][k] = max(F[d][k], s[k] - w * (axes[i] + axes[b]));
                    }
                }
            }
            for (int j = 0; j < J; j++) {

                both[j] += r % d ? max(F[d][j], DEN * Q[d]) : F[d][j] + DEN * Q[d];
            }
        }
        // Reserve the bad pairs on multiples of the first unaligned
        // step in use by the other root. rep restricts all earlier
        // unaligned steps to this root. no takes only the latter option.
        for (int j = 0; j < J; j++) {
            int no = 0, rep = both[j], win = 0;
            for (int d = 1; d <= D; d++) {
                if (r % d == 0) {
                    no += F[d][j] + DEN * Q[d];
                    continue;
                }
                no += F[d][j];
                int diff = max(0, F[d][j] - DEN * Q[d]);
                if (Q[d])
                    win = max(win, rep - diff - levels[j] * bad(m / d, M / d));
                rep -= max(0, DEN * Q[d] - F[d][j]);
            }
            V[j] = max(win, no);
        }
    }
};

// Single-pair exceptions in the absence of a specified witness.
int specials(int n, int p, int q, int size, int t) {
    int z = 0;
    auto pass = [&](initializer_list<int> list, int d) {
        if ((int)list.size() < size)
            return false;
        int e = p;
        for (int i : list) {
            int x = p + i * d;
            if (x < 0 || x > n || x == q)
                return false;
            e = max(e, x);
        }
        return e >= t;
    };
    for (int i = 1; 2 * i <= n; i++)
        for (int d : {i, -i}) {
            if (pass({-2, 1, 2}, d))
                z++;
            if (pass({1, 2, 4}, d) || pass({1, 2, 3, 4, 6}, d))
                z++;
        }
    return z;
}

// Section 5. Test an upper bound for each of two cross-intersecting
// edge sets. The callback is increasing in both arguments.
template <class F> bool cross_limits(int x, int y, int f, int g, F callback) {
    if (x == 0 || y == 0)
        return callback(x, y);
    return callback(x, min(y, 1)) || callback(min(x, 1), y) || callback(min(x, 4), min(y, 4)) ||
           callback(min(x, f + 1), min(y, 2)) || callback(min(x, 2), min(y, g + 1)) ||
           callback(min(x, f), min(y, g));
}

// Sections 6 and 7. Bit i is the point i. The intersection of a set
// with its shift by the first gap counts consecutive links of that gap.
using Bits = uint64_t;
Bits one(int x) {
    return Bits(1) << x;
}
int first(Bits x) {
    return __builtin_ctzll(x);
}
int length(Bits x) {
    return __builtin_popcountll(x);
}
bool progression(Bits x) {
    if (!x)
        return false;
    if (!(x & (x - 1)))
        return true;
    return length(x & (x >> (first(x & (x - 1)) - first(x)))) + 1 == length(x);
}
int local_degree(int n, int a, int g) {
    int x = 0;
    if (g == 6 && n >= 18)
        x = 1;
    if (g == 12 && n >= 24)
        x = 1 + (n >= 36);
    if (g == 24 && n >= 48)
        x = 1;
    if (3 * a > n)
        x = 0;
    return n - max(2, a - x);
}
struct Window {
    // p,q are coordinates, in either order. t is now an absolute
    // coordinate. A p-only witness has to meet all actual q-only
    // members. slots holds q-only APs of size >=4. cover also includes
    // all shared APs of size >=3 and records normalized outward and inward extents.
    int n, p, q, t, a, b;
    Bits full;
    int g[E][E]{};
    struct Edge {
        int x, y, miss;
        bool isAP;
    };
    vector<Edge> edges;
    vector<Bits> slots, threes;
    struct Slot {
        Bits w;
        int d, i, j;
    };
    vector<Slot> cover;
    int population = 0;
    int height[E]{}, tail[E]{};
    Window(int n, int p, int q, int t, int a, int b, int *mask, int labels)
        : n(n), p(p), q(q), t(t), a(a), b(b) {
        full = (one(n + 1) - 1) ^ one(p) ^ one(q);
        for (int d = 1; 2 * d <= n; d++)
            for (int x = 0; x <= t; x++) {
                Bits w = 0;
                for (int y = x; y <= n; y += d) {
                    w |= one(y);
                    if (y < t)
                        continue;
                    if ((w & one(q)) && !(mask[d] & ~labels) &&
                        y - x >= d * ((w & one(p)) ? 2 : max(3, a))) {
                        int i = (q - x) / d, j = (y - q) / d;
                        if (q > p)
                            swap(i, j);
                        cover.push_back({w, d, i, j});
                    }
                    if ((w & one(p)) || !(w & one(q)) || (mask[d] & ~labels))
                        continue;
                    if (y - x >= d * max(3, a))
                        slots.push_back(w);
                    if (a == 2 && y - x == 2 * d)
                        threes.push_back(w);
                }
            }
        // maximum number of ordinary slots retained with l crooked rows through q,x
        int mn = p < q ? p + 1 : 0, mx = q < p ? p - 1 : n;
        for (Bits i = full; i; i &= i - 1) {
            int x = first(i), c = min(q, x), h = max(q, x);
            height[x] = 2;
            // CONTACTS.md section 2. Keep only hulls avoiding p.
            if (q < t && x < t) {
                Bits C = (one(n + 1) - 1);
                for (int y = t; y <= n; y++)
                    if (y != p) {
                        int d = gcd(abs(q - x), y - q);
                        Bits H = 0;
                        for (int j = c; j <= y; j += d)
                            H |= one(j);
                        if (!(H & one(p)))
                            C &= H;
                        tail[x]++;
                    }
                height[x] = length(C);
            }
            // G[s][z] counts eligible ordinary slots through x in [s,z].
            int G[E][E]{};
            for (int s = c; s >= mn; s--)
                for (int z = h; z <= mx; z++) {
                    int v = s <= t && t <= z && z - s >= max(a, 3);
                    if (s < c)
                        v += G[s + 1][z];
                    if (z > h)
                        v += G[s][z - 1];
                    if (s < c && z > h)
                        v -= G[s + 1][z - 1];
                    G[s][z] = v;
                    int l = min(n, (n - 1 - z + s) * width[h - c]);
                    g[x][l] = max(g[x][l], v);
                }
            for (int l = n; l > 0; l--)
                g[x][l - 1] = max(g[x][l - 1], g[x][l]);
        }
        if (b == 2)
            for (Bits i = full; i; i &= i - 1)
                for (Bits j = i & (i - 1); j; j &= j - 1) {
                    int x = first(i), y = first(j);
                    if (q > p && y < t)
                        continue;
                    int miss = 0;
                    Bits parts = one(x) | one(y);
                    for (auto s : slots)
                        miss += !(parts & s);
                    bool is = progression(parts | one(p));
                    if (is) {
                        int d = (max(y, p) - min(x, p)) / 2;
                        is = !(mask[d] & labels) && min(p, x) <= t && max(p, y) >= t;
                    }
                    edges.push_back({x, y, miss, is});
                }
    }
    unordered_map<Bits, int> caps;
    void set_caps(Window &other) {
        for (auto s : slots)
            caps[s] = other.contact_limit(s ^ one(q));
    }
    bool include(Bits s) const {
        return (s & one(p)) || caps.at(s) >= population;
    }
    // Recompute root q charges for the slots compatible with w.
    // Each row i can have a different last inward endpoint.
    int fee(Bits w, int c, int req, int *out = nullptr) const {
        Bits z[E][E]{};
        for (auto [s, d, i, j] : cover)
            if (progression(w & s) && include(s))
                z[d][i] |= one(j);
        int x = q < p ? q : n - q, y = n - x, bad = P(n) - x / 2 - y / 2 - min(x, y) - n + 1;
        int total[J]{};
        for (int d = 1; 2 * d <= n; d++) {
            int lo = (abs(q - t) + d - 1) / d, ans[J]{}, acc[E][J]{};
            for (int i = 0; i <= x / d; i++) {
                int high[J];
                fill_n(high, J, INT_MIN);
                int ct = 0;
                for (int j = lo; j <= y / d; j++) {
                    if (z[d][i] & one(j))
                        ct++;
                    for (int k = 0; k < J; k++) {
                        high[k] = max(high[k], DEN * ct - levels[k] * mixed[i][j]);
                        acc[j][k] += high[k];
                        ans[k] = max(ans[k], acc[j][k] - levels[k] * (axes[i] + axes[j]));
                    }
                }
            }
            for (int k = 0; k < J; k++)
                total[k] += ans[k];
        }
        int top = INT_MAX;
        for (int j = 0; j < J; j++)
            top = min(top, total[j] + levels[j] * (bad - c) - req);
        if (out)
            for (int j = 0; j < J; j++)
                out[j] = total[j] + levels[j] * (bad - c) - req;
        return top;
    }
    int special(Bits w) {
        auto match = [&](int d, initializer_list<int> pattern) {
            if (int(pattern.size()) < a)
                return false;
            Bits z = one(q);
            for (int i : pattern) {
                int x = q + i * d;
                if (x < 0 || x > n || x == p)
                    return false;
                z |= one(x);
            }
            if (q < p && 63 - __builtin_clzll(z) < t)
                return false;
            return progression(z & w);
        };
        int count = 0;
        for (int i = 1; 2 * i <= n; i++)
            for (int d : {i, -i}) {
                if (match(d, {-2, 1, 2}))
                    count++;
                if (match(d, {1, 2, 4}) || match(d, {1, 2, 3, 4, 6}))
                    count++;
            }
        return count;
    }
    // Degree after excluding i earlier contacts.
    int touch(int x, int i) const {
        return max(0, min(local_degree(n, a, abs(q - x)) - i, max(tail[x], n - height[x] - i)));
    }
    int contact_limit(Bits pts) const {
        int s = 0, k = 0, vs[52];
        for (; pts; pts &= pts - 1)
            vs[k++] = first(pts);
        sort(vs, vs + k, [&](int x, int y) { return touch(x, 0) < touch(y, 0); });
        for (int i = 0; i < k; i++)
            s += touch(vs[i], i);
        return s;
    }
    // Seek a p-only set w. u,v count p-only and q-only crooked
    // members. limit bounds lost q-only slots from the p prices.
    // k bounds q-only triples and th bounds the APs among them.
    // lc is the p charge at its allowed AP triple count, rq the
    // initial q charge. req already allows both AP triple counts.
    bool possible(int v, int limit, int th, Window &other, int lc, int rq, int req, int k, int u,
                  bool multiple = false) {
        if (limit < 0)
            return false;

        if (b > 6)
            return true;
        auto check = [&](Bits w) {
            if (progression(w)) {
                if (multiple)
                    return false;
                auto &c = length(w) == 3 ? other.threes : other.slots;
                if (find(c.begin(), c.end(), w) == c.end())
                    return false;
            }
            if (p < q && 63 - __builtin_clzll(w) < t)
                return false;

            if (contact_limit(w ^ one(p)) < v)
                return false;
            int loss = th;
            for (auto s : threes)
                loss -= bool(s & w);
            loss = max(loss, 0);
            int shortfall = loss;
            if (loss > limit)
                return false;
            for (auto s : slots)
                if ((!progression(s & w) || !include(s)) && ++loss > limit)
                    return false;
            // After mandatory losses only limit-loss further q-only
            // slots may be absent. Bound contacts of v with the witness.
            int sum = 0;
            for (Bits j = w ^ one(p); j; j &= j - 1) {
                int x = first(j);
                int occ = g[x][0];
                for (auto s : slots)
                    if ((s & one(x)) && ((s & (s >> 1)) != 0) &&
                        (!progression(s & w) || !include(s)))
                        --occ;
                int d = touch(x, 0);
                while (d && g[x][d] + limit - loss < occ)
                    d--;
                sum += d;
            }
            if (sum < v)
                return false;
            int offs = 0;
            for (auto s : other.slots)
                offs += !progression(s & w) || !other.include(s);

            int avail = other.fee(w, lc, req) + DEN * int(slots.size());
            if (avail < DEN * loss)
                return false;
            int sp = special(w);
            if (!k)
                return fee(w, max(rq, 2 * v - sp), req) >= DEN * (offs - int(other.slots.size()));
            int scores[J];
            int mn = fee(w, rq, req, scores) + DEN * int(other.slots.size());
            if (mn < DEN * offs)
                return false;
            int lim = min(mn / DEN, int(other.slots.size())), all[1024]{}, aps[1024]{};
            for (auto &e : other.edges)
                if (((one(e.x) | one(e.y)) & w) && e.miss <= lim) {
                    int l = other.cost(e, u);
                    if (l <= lim) {
                        all[l]++;
                        aps[l] += e.isAP;
                    }
                }
            // Group candidate q-triples by how many p-only slots
            // they force out. The histograms are cumulative below.
            int count = 0, mp = 0;
            for (int i = 0; i <= lim; i++) {
                count += all[i];
                mp += aps[i];
                if (!count || i < offs)
                    continue;
                int y = min(k, count), h = min({mp, y, th});
                if (avail < DEN * (loss - shortfall + th - h))
                    continue;
                int rc = max(rq, 2 * v - y + h - sp);
                bool ok = true;
                for (int j = 0; j < J; j++)
                    if (scores[j] - levels[j] * (rc - rq) +
                            DEN * (int(other.slots.size()) - i - th + h) <
                        0)
                        ok = false;
                if (ok)
                    return true;
            }
            return false;
        };
        // First ask for one actual minimum. If multiple is set,
        // count crooked witnesses of any allowed size, up to u.
        int remaining = u;
        auto walk = [&](auto &&self, Bits w, Bits left, int s) -> bool {
            if (!s) {
                if (!check(w))
                    return false;
                if (!multiple)
                    return true;
                return --remaining <= 0;
            }
            for (; length(left) >= s; left &= left - 1)
                if (self(self, w | (left & -left), left & (left - 1), s - 1))
                    return true;
            return false;
        };
        if (!multiple)
            return walk(walk, one(p), full, b);
        if (!remaining)
            return true;
        for (int j = b; j < n; j++)
            if (walk(walk, one(p), full, j))
                return true;
        return false;
    }
    // If v crooked members meet x or y, at least this many of our slots are absent.
    int cost(const Edge &e, int v) const {
        if (v > touch(e.x, 0) + touch(e.y, 1) || v > touch(e.y, 0) + touch(e.x, 1))
            return 10000;
        int f = touch(e.y, 0), extra = 10000;
        for (int i = max(0, v - f); i <= min(v, touch(e.x, 0)); i++) {
            int c = g[e.x][0] - g[e.x][i], d = g[e.y][0] - g[e.y][v - i];
            extra = min(extra, max(c, d));
        }
        return e.miss + extra;
    }
};
struct Counts {
    int u, v, p, q, x, y, f, g;
};
long long pairs, first_tests, minimum_tests, further;
// With fixed step choices, z includes the other root's
// exclusive slots. margin is an upper bound for the slack
// in twentieths before adding back exclusive AP triples.
struct Price {
    int z[J]{}, bad;
    void fill(const Direction &dir, int *mask, int labels) {
        bad = dir.Pbad - dir.n + 1;
        fill_n(z, J, 0);
        for (int d = 1; 2 * d <= dir.n; d++) {
            for (int j = 0; j < J; j++) {
                if (!(mask[d] & labels))
                    z[j] += dir.F[d][j];
                if (!(mask[d] & ~labels))
                    z[j] += DEN * dir.Q[d];
            }
        }
    }
    int margin(int cost, int total) {
        int w = INT_MAX;
        for (int j = 0; j < J; j++)
            w = min(w, z[j] + levels[j] * (bad - cost) - total);
        return w;
    }
};
struct Position {
    vector<Counts> vals;
    int n, m, r, t, a, b, h;
    Position(int n, int m, int r, int t, int a, int b)
        : n(n), m(m), r(r), t(t), a(a), b(b), h(n - r - m) {}
    bool run() {
        // One bit per possible prime power just beyond the exponent in r.
        // Bit set means that the right root can use the associated steps.
        int masks[E]{}, bits = 0;
        for (int p = 2; 2 * p <= n; p++) {
            bool prime = true;
            for (int k = 2; k * k <= p; k++)
                if (p % k == 0)
                    prime = false;
            int x = p;
            while (r % x == 0)
                x *= p;
            if (prime && 2 * x <= n) {
                for (int d = x; 2 * d <= n; d += x)
                    masks[d] |= 1 << bits;
                bits++;
            }
        }
        Direction A(n, m, r, t, max(a, 3), max(b, 3)), B(n, h, r, r - t, max(b, 3), max(a, 3));
        int sp = specials(n, m, m + r, b, m + t), sq = specials(n, m + r, m, a, 0);
        Direction A0(n, m, r, t, a, b), B0(n, h, r, r - t, b, a);
        Ordinary lj;
        lj.fill(n, m, r, t, a, b, (A0.both[0] - A0.F[1][0]) / DEN - A0.Q[1]);
        for (int labels = 0; labels < (1 << bits); labels++) {
            int red = 0;
            for (int d = 2; 2 * d <= n; d++)
                if (masks[d]) {
                    red += max(A0.Q[d], B0.Q[d]);
                    if (!(masks[d] & labels))
                        red -= B0.Q[d];
                    if (!(masks[d] & ~labels))
                        red -= A0.Q[d];
                }
            Price xp, yp;
            xp.fill(A, masks, labels);
            yp.fill(B, masks, ~labels);
            unique_ptr<Window> X, Y;
            // Counts of the available exclusive AP triples.
            int pm = 0, qm = 0;
            for (int d = 1; 2 * d <= n; d++) {
                auto tris = [](int L, int U, int t, int r, int d) {
                    int l = L / d, h = r % d ? U / d : r / d - 1, c = (t + d - 1) / d;
                    return max(0, min(h, 2) - max(c, 2 - l) + 1);
                };
                if (b == 2 && !(masks[d] & labels))
                    pm += tris(m, r + h, t, r, d);
                if (a == 2 && !(masks[d] & ~labels))
                    qm += tris(h, r + m, r - t, r, d);
            }
            for (auto [u, v, p, q, x, y, f, g] : vals) {
                pairs++;
                int total = DEN * (goal(n) - n + 1 - u - v);
                int top = min(pm, 3 * a), bot = min(qm, 3 * (b == B_CAP ? n : b));
                if (xp.margin(p, total) + DEN * (top + bot) < 0 ||
                    yp.margin(q, total) + DEN * (top + bot) < 0)
                    continue;
                // First apply the triple histogram without a witness.
                auto side = [&](int u, int v, int lp, int k, int ap, int other, int sp,
                                Price &price, Window &W) {
                    if (W.b != 2)
                        return true;
                    int budget = price.margin(lp, total) + DEN * (ap + other);
                    if (budget < 0)
                        return false;
                    int lim = budget / DEN;
                    lim = min(lim, int(W.slots.size()));
                    int count[1024]{}, good[1024]{};
                    for (auto &e : W.edges)
                        if (e.miss <= lim) {
                            int c = W.cost(e, v);
                            if (c <= lim) {
                                count[c]++;
                                good[c] += e.isAP;
                            }
                        }
                    int num = 0, mp = 0;
                    for (int i = 0; i <= lim; i++) {
                        num += count[i];
                        mp += good[i];
                        if (!num)
                            continue;
                        int q = min(k, num), m = min({mp, ap, q});
                        if (price.margin(max(lp, 2 * u - q + m - sp), total) +
                                DEN * (m + other - i) >=
                            0)
                            return true;
                    }
                    return false;
                };
                auto attempt = [&](int k, int l) {
                    if ((b == 2 && k == 0) || (a == 2 && l == 0))
                        return false;
                    int hp = min(k, top), hq = min(l, bot);
                    int cp = max(p, 2 * u - k + hp - sp), cq = max(q, 2 * v - l + hq - sq);
                    if (xp.margin(cp, total) + DEN * (hp + hq) < 0 ||
                        yp.margin(cq, total) + DEN * (hp + hq) < 0)
                        return false;
                    int ip = max(p, 2 * u - k - sp), iq = max(q, 2 * v - l - sq);
                    for (int j = 0; j < RATE; j++) {
                        auto [cx, cy] = rates[j];
                        if (lj.size[j] + cx * (P(n) - ip - n + 1) + cy * (P(n) - iq - n + 1) <
                            total + DEN * red)
                            return false;
                    }
                    first_tests++;
                    if (!X) {
                        X = make_unique<Window>(n, m, m + r, m + t, a, b, masks, labels);
                        Y = make_unique<Window>(n, m + r, m, m + t, b, a, masks, ~labels);
                        X->set_caps(*Y);
                        Y->set_caps(*X);
                        require(X->slots.size() < 1024 && Y->slots.size() < 1024);
                        require(int(X->threes.size()) == qm && int(Y->threes.size()) == pm);
                    }
                    X->population = u;
                    Y->population = v;
                    if (!side(u, v, p, k, hp, hq, sp, xp, *X) ||
                        !side(v, u, q, l, hq, hp, sq, yp, *Y))
                        return false;
                    minimum_tests++;
                    auto test1 = [&](bool multi = false) {
                        return X->possible(v, (xp.margin(cp, total) + DEN * (hp + hq)) / DEN, hq,
                                           *Y, cp, q, total - DEN * (hp + hq), l, u, multi);
                    };
                    auto test2 = [&](bool multi = false) {
                        return Y->possible(u, (yp.margin(cq, total) + DEN * (hp + hq)) / DEN, hp,
                                           *X, cq, p, total - DEN * (hp + hq), k, v, multi);
                    };
                    if (!(b < a ? test1() && test2() : test2() && test1()))
                        return false;
                    further++;
                    if (n <= 19 && (!test1(true) || !test2(true)))
                        return false;
                    return true;
                };
                if (cross_limits(x, y, f, g, attempt))
                    return true;
            }
        }
        return false;
    }
};

// Enumerate all pairs of crooked counts for this n,a,b together.
// A quick rejection using the maximum at each price is followed
// by testing the same inequalities separately on each count pair.
long long positions = 0, past_inventory = 0, positions_to_refine = 0, joint_tests = 0;
struct Group {
    int cost[2][J];
    vector<array<int, 4>> vals;

    Group() {
        for (int i = 0; i < 2; i++)
            fill_n(cost[i], J, INT_MIN);
    }
    void add(int n, int u, int v, int p, int q) {
        vals.push_back({u, v, p, q});
        for (int k = 0; k < 2; k++)
            for (int j = 0; j < J; j++) {
                int s = DEN * (u + v) + (DEN - levels[j]) * (n - 1);
                cost[k][j] = max(cost[k][j], s - levels[j] * (k ? q : p));
            }
    }
    bool test(int n, int m, int r, int t, int a, int b) {
        int target = DEN * goal(n);
        int h = n - m - r;
        ++positions;
        int slots = 0;
        // Count 0 <= i <= x, lo <= j <= hi, i+j >= k.
        auto count = [](int x, int lo, int hi, int k) {
            if (hi < lo)
                return 0;
            auto p = [](int x) { return x < 2 ? 0 : P(x); };
            int under = p(k - lo + 1) - p(k - lo - x) - p(k - hi) + p(k - hi - x - 1);
            return (x + 1) * (hi - lo + 1) - under;
        };
        for (int d = 1; 2 * d <= n; d++) {
            int i = m / d, j = h / d, x = (t + d - 1) / d, y = (r - t + d - 1) / d;
            if (r % d)
                slots += max(count(i, x, (r + h) / d, b), count(j, y, (r + m) / d, a));
            else
                slots += (i + 1) * (j + 1) - (r == d) + count(i, x, r / d - 1, b) +
                         count(j, y, r / d - 1, a);
        }
        if (DEN * slots + cost[0][0] < target)
            return false;
        ++past_inventory;
        Direction B(n, h, r, r - t, b, a);
        require(slots * DEN == B.both[0]);
        for (int j = 0; j < J; j++)
            if (B.both[j] + cost[1][j] + levels[j] * B.Pbad < target)
                return false;
        Direction A(n, m, r, t, a, b);
        for (int j = 0; j < J; j++)
            if (A.both[j] + cost[0][j] + levels[j] * A.Pbad < target)
                return false;
        ++joint_tests;
        Ordinary lj;
        lj.fill(n, m, r, t, a, b, (A.both[0] - A.F[1][0]) / DEN - A.Q[1]);
        Position fine(n, m, r, t, a, b);
        unique_ptr<Direction> C, D;
        int mp, mq, sp, sq;
        for (auto [u, v, p, q] : vals) {
            int z = target - DEN * (u + v + n - 1);
            bool ok = true;
            for (int j = 0; j < J && ok; j++) {
                int w = levels[j];
                if (A.both[j] + w * (A.Pbad - p - n + 1) < z ||
                    B.both[j] + w * (B.Pbad - q - n + 1) < z)
                    ok = false;
            }
            if (!ok || !lj.ok(n, u, v, p, q))
                continue;
            if (!C) {
                C = make_unique<Direction>(n, m, r, t, max(a, 3), max(b, 3));
                D = make_unique<Direction>(n, h, r, r - t, max(b, 3), max(a, 3));
                mp = B.other - D->other;
                mq = A.other - C->other;
                sp = specials(n, m, m + r, b, m + t);
                sq = specials(n, m + r, m, a, 0);
            }
            for (int j = 0; j < J && ok; j++) {
                int w = levels[j];
                if (A.V[j] + w * (A.Pbad - u - n + 1) < z || B.V[j] + w * (B.Pbad - v - n + 1) < z)
                    ok = false;
            }
            if (!ok)
                continue;
            auto check = [&](int t, int k) {
                int hp = min({mp, 3 * a, t}), hq = min({mq, 3 * (b == B_CAP ? n : b), k});
                int ip = max(p, 2 * u - t - sp), iq = max(q, 2 * v - k - sq);
                int cp = max(p, 2 * u - t + hp - sp), cq = max(q, 2 * v - k + hq - sq);
                for (int j = 0; j < J; j++) {
                    int w = levels[j];
                    if (A.both[j] + w * (A.Pbad - ip - n + 1) < z ||
                        B.both[j] + w * (B.Pbad - iq - n + 1) < z)
                        return false;
                    int zz = z - DEN * (hp + hq);
                    if (C->both[j] + w * (C->Pbad - cp - n + 1) < zz ||
                        D->both[j] + w * (D->Pbad - cq - n + 1) < zz)
                        return false;
                }
                return lj.ok(n, u, v, ip, iq);
            };
            auto [x, f] = triples(n, a, b, v);
            auto [y, g] = triples(n, b, a, u, b == B_CAP);
            if (cross_limits(x, y, f, g, check))
                fine.vals.push_back({u, v, p, q, x, y, f, g});
        }
        if (fine.vals.empty())
            return false;
        ++positions_to_refine;
        if (fine.run())
            return true;
        return false;
    }
    void run(int n, int a, int b) {
        for (int r = 1; r <= n; r++)
            for (int m = 0; m + r <= n; m++)
                for (int t = 0; t <= r; t++) {
                    if (test(n, m, r, t, a, b)) {
                        fprintf(stderr, "Survived n=%d a=%d b=%d m=%d r=%d t=%d\n", n, a, b, m, r,
                                t);
                        require(false);
                    }
                }
    }
};

long long bands = 0, individuals = 0;
void run() {
    init_intervals();
    init_primitive();
    isolation();
    deficits();
    grids();
    sides();
    envelope();
    fees();
    inventories();
    ordinary_stock();
    prelim();
    for (int n = 15; n <= L; n++) {
        for (int a = 2; a < n; a++) {
            if (2 * (a + 1) > n + Band{n, a + 1, 2, 0, 0, 0, 0}.threshold())
                continue;
            strengthen(n, a);
            int cap0 = min({K(n - 1, a), (n - 1) * (n - 2) / a});
            bool ok[1300]{};
            for (int v = 0; v <= cap0; v++) {
                int k = 2;
                while (k < T && K(n - 1, k) < v)
                    k++;
                Band rng{n, a + 1, k, 0, K(n, a + 1), v, v};
                // The earlier certificate is only a filter here.
                ok[v] = unresolved(rng, false);
                bands += ok[v];
            }
            for (int b = 2; b <= B_CAP; b++) {
                int ucap = max_count(n, a, b);
                int vcap = min({max_count(n, b == B_CAP ? n - 1 : b, a), ucap, cap0});
                if (vcap + ucap + n - 1 + stock[n][min(a, b)] < goal(n))
                    continue;
                Group g;

                for (int v = 0; v <= vcap; v++) {
                    if (!ok[v])
                        continue;

                    for (int u = max({n + 1 - v, v, goal(n) - stock[n][min(a, b)] - n + 1 - v});
                         u <= ucap; u++) {
                        auto [x, f] = triples(n, a, b, v);
                        auto [y, g2] = triples(n, b, a, u, b == B_CAP);
                        int p = intrinsic(n, u, b, x), q = intrinsic(n, v, a, y);
                        q = max(q, lower(n, a, v));
                        if ((n - 4) * p + P(b) * u > (n - 3) * P(n - 1) ||
                            (n - 4) * q + P(a) * v > (n - 3) * P(n - 1))
                            continue;
                        if (p > P(n - 1) || q > P(n - 1))
                            continue;
                        int A = INT_MAX, B = A;
                        for (int j = 0; j < W; j++) {
                            int w = weight[j];
                            A = min(A, (w * (P(n) - p) + (1000 - w) * (n - 1) +
                                        min(fee[n][2][j], fee[n][b][j] + 1000 * small(b))) /
                                           1000);
                            B = min(B, (w * (P(n - 1) - q) + fee[n][min(a, T)][j]) / 1000);
                        }
                        if (u + v + A + B < goal(n))
                            continue;
                        individuals++;
                        g.add(n, u, v, p, q);
                    }
                }
                if (!g.vals.empty())
                    g.run(n, a, b);
            }
        }
    }
    printf("n=15..50: %lld ranges after TWO-POINTS, %lld count pairs\n", bands, individuals);
    printf("%lld positions, %lld past inventory, %lld joint tests, %lld positions to refine\n",
           positions, past_inventory, joint_tests, positions_to_refine);
    printf("%lld labelled count pairs, %lld initial triple tests, %lld minimum tests, %lld further "
           "counts\n",
           pairs, first_tests, minimum_tests, further);
    puts("No surviving case.");
}
} // namespace pair_check

int main() {
    pair_check::run();
}
