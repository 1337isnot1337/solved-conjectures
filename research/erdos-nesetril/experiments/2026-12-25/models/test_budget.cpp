#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using U = unsigned long long;
void require(bool ok) {
    if (!ok) {
        fprintf(stderr, "Check failed or malformed input.\n");
        exit(1);
    }
}
int pc(U x) { return popcount(x); }
U bit(int i) { return 1ull << i; }
#define EACH(i, S)                                                                             \
    for (U temp##i = (S), i; temp##i && (i = countr_zero(temp##i), 1); temp##i &= temp##i - 1)
constexpr int M = 42;
int loss(U *g, int a, int b) {
    int s = 5 * pc(g[a] & g[b]);
    U m = (g[a] | g[b]) & ~(bit(a) | bit(b));
    while (m) {
        int i = countr_zero(m);
        m &= m - 1;
        s += pc(g[i] & m);
    }
    return s;
}
constexpr int unit = 10000000;
int wt(int l) { return l > 9 ? 0 : 1 + (3 * unit - 1) / (17 + 3 * l); }
int lower(int l) { return 3 * unit / (17 + 3 * l); }
struct Model {
    int n, k;
    U g[M]{}, red[M]{}, central[M]{};
    int d[M]{};
    int base[M][M]{};
    vector<pair<int, int>> Q;
    int w = 0;
    bool exceptional = false;
    bool read() {
        int got = scanf("%d%d", &n, &k);
        if (got == EOF) {
            require(feof(stdin) && !ferror(stdin));
            return false;
        }
        require(got == 2 && n >= 6 && n <= M && k >= 1 && k <= 41);

        for (int i = 0; i < n; i++) {
            require(scanf("%llu", &g[i]) == 1 && g[i] < bit(n) && !(g[i] & bit(i)) &&
                    pc(g[i]) <= 5);
        }
        for (int j = 0; j < k; j++) {
            int x, y;
            require(scanf("%d%d", &x, &y) == 2 && x >= 0 && x < n && y >= 0 && y < n &&
                    (g[x] & bit(y)) && !(red[x] & bit(y)));
            Q.emplace_back(x, y);
            red[x] |= bit(y);
            red[y] |= bit(x);
            d[x]++;
            d[y]++;
            base[x][y] = base[y][x] = loss(g, x, y);
            require(base[x][y] <= 9);
            w += wt(base[x][y]);
        }
        for (auto [x, y] : Q)
            if (d[x] == 5 && d[y] == 5)
                central[x] |= bit(y), central[y] |= bit(x);
        vector<int> costs;
        for (auto [x, y] : Q)
            if (central[x] & bit(y))
                costs.push_back(base[x][y]);
        require(!costs.empty() && w > 2 * unit);
        exceptional = k == 16 || (k == 18 && costs == vector<int>(4, 5)) ||
                      (k == 19 && costs == vector<int>(6, 6));
        return true;
    }
};
vector<Model> V;
unsigned long long nodes = 0;
struct Map {
    U dom = 0, ran = 0;
    int f[M]{}, b[M]{};
    void add(int x, int y) {
        dom |= bit(x);
        ran |= bit(y);
        f[x] = y;
        b[y] = x;
    }
};
// A and B have respective marked vertices z and zz identified.
// Return true for any overlap that our necessary tests do not exclude.
struct Glue {
    Model &A, &B;
    int z, zz;
    bool test(const Map &m) {
        ++nodes;
        // The edge at zz in B must lie outside the red edges of A.
        U options = B.central[zz];
        EACH (y, options & m.ran)
            if (A.red[z] & bit(m.b[y]))
                options ^= bit(y);
        if (!options)
            return false;
        // Project edges between identified vertices to each copy. There
        // is no assumption that other vertices of the two copies are distinct.
        U a[M], b[M];
        memcpy(a, A.g, sizeof(a));
        memcpy(b, B.g, sizeof(b));
        U left = 0, right = 0;
        int best = 100;
        EACH (x, m.dom) {
            int y = m.f[x];
            EACH (i, A.g[x] & m.dom)
                b[y] |= bit(m.f[i]);
            EACH (i, B.g[y] & m.ran)
                a[x] |= bit(m.b[i]);
            if (pc(a[x]) > 5 || pc(b[y]) > 5)
                return false;
            U p = a[x] & ~m.dom, q = b[y] & ~m.ran;
            int forced = pc(a[x]) + pc(q) - 5;
            if (forced > 0) {
                if (pc(p) < forced || pc(q) < forced)
                    return false;
                // At least one unmatched pair must coincide. If every neighbor
                // on one side has to match, fix its first vertex. Prefer short lists.
                int cost = pc(p) * pc(q);
                if (forced == pc(p))
                    p &= -p, cost = pc(q);
                else if (forced == pc(q))
                    q &= -q, cost = pc(p);
                if (cost < best)
                    best = cost, left = p, right = q;
            }
        }
        // Bound losses from both projections whenever both ends are known.
        int S = A.w, T = B.w;
        for (auto [x, y] : A.Q) {
            int l = loss(a, x, y);
            if (m.dom & bit(x) && m.dom & bit(y))
                l = max(l, loss(b, m.f[x], m.f[y]));
            if (l > 9)
                return false;
            S -= wt(A.base[x][y]) - wt(l);
            if (S <= 2 * unit)
                return false;
        }
        for (auto [x, y] : B.Q) {
            int l = loss(b, x, y);
            if (m.ran & bit(x) && m.ran & bit(y))
                l = max(l, loss(a, m.b[x], m.b[y]));
            if (l > 9)
                return false;
            T -= wt(B.base[x][y]) - wt(l);
            if (T <= 2 * unit)
                return false;
        }
        if (!left)
            return true;
        EACH (x, left)
            EACH (y, right) {
                Map h = m;
                h.add(x, y);
                if (test(h))
                    return true;
            }
        return false;
    }
};
// Can any ordinary central edge outside A's red edges touch z?
bool can(Model &A, int x, int z) {
    for (auto &B : V) {
        if (B.exceptional)
            continue;
        for (int zz = 0; zz < B.n; zz++)
            if (B.central[zz]) {
                EACH (xx, B.g[zz]) {
                    if (!(B.central[zz] & ~bit(xx)))
                        continue;
                    Map m{};
                    m.add(x, xx);
                    m.add(z, zz);
                    if (Glue{A, B, z, zz}.test(m))
                        return true;
                }
            }
    }
    return false;
}

// Skip only after finding a bijection preserving both graphs.
struct Isomorphism {
    const Model &A, &B;
    U choices[M]{};
    bool match(const Map &m) {
        if (pc(m.dom) == A.n)
            return true;
        int best = M + 1, x = -1;
        U options = 0;
        for (int i = 0; i < A.n; ++i)
            if (!(m.dom & bit(i))) {
                U p = choices[i] & ~m.ran;
                EACH (j, m.dom) {
                    p &= (A.g[i] & bit(j)) ? B.g[m.f[j]] : ~B.g[m.f[j]];
                    p &= (A.red[i] & bit(j)) ? B.red[m.f[j]] : ~B.red[m.f[j]];
                }
                if (!p)
                    return false;
                if (pc(p) < best) {
                    best = pc(p);
                    options = p;
                    x = i;
                }
            }
        EACH (y, options) {
            Map h = m;
            h.add(x, y);
            if (match(h))
                return true;
        }
        return false;
    }
    bool equal() {
        if (A.n != B.n || A.k != B.k || A.w != B.w)
            return false;
        for (int x = 0; x < A.n; x++) {
            for (int y = 0; y < B.n; y++)
                if (A.d[x] == B.d[y] && pc(A.g[x]) == pc(B.g[y]))
                    choices[x] |= bit(y);
            if (!choices[x])
                return false;
        }
        return match(Map{});
    }
};
using Profile = array<int, 5>;
map<Profile, array<int, 10>> budget;
unsigned long long vectors_checked = 0;
void allowances(Model &A, int start, int W) {
    if (W <= 2 * unit)
        return;
    ++vectors_checked;
    int central = 0;
    for (auto [x, y] : A.Q)
        if (A.central[x] & bit(y))
            central += lower(A.base[x][y]);
    // Round the excess up and the denominator down.
    int delta = 1 + ((long long)(W - 2 * unit) * unit - 1) / central;
    for (int x = 0; x < A.n; x++)
        if (A.central[x]) {
            Profile p{};
            int k = 0;
            EACH (y, A.red[x])
                p[k++] = A.base[x][y];
            require(k == 5);
            sort(p.begin(), p.end());
            auto &row = budget[p];
            EACH (y, A.central[x]) {
                int l = A.base[x][y];
                row[l] = max(row[l], delta);
            }
        }
    for (int j = start; j < A.k; j++) {
        auto [x, y] = A.Q[j];
        int l = A.base[x][y];
        if (l == 9)
            continue;
        A.base[x][y] = A.base[y][x] = l + 1;
        allowances(A, j, W - wt(l) + wt(l + 1));
        A.base[x][y] = A.base[y][x] = l;
    }
}

void verify(Model &A) {
    // All endpoints of exceptional central edges must be safe.
    // For an ordinary model it suffices to protect one central edge.
    U safe = 0, tried = 0;
    for (auto [x, y] : A.Q)
        if (A.central[x] & bit(y)) {
            for (int i : {x, y})
                if (!(tried & bit(i))) {
                    tried |= bit(i);
                    bool ok = true;
                    EACH (z, A.g[i])
                        if (can(A, i, z)) {
                            ok = false;
                            break;
                        }
                    if (ok)
                        safe |= bit(i);
                }
            bool protected_edge = (safe & bit(x)) && (safe & bit(y));
            if (!A.exceptional) {
                if (protected_edge)
                    return;
                continue;
            }
            require(protected_edge);
            bool square = false;
            EACH (t, A.central[x] & ~bit(y)) {
                if (A.central[t] & A.central[y] & ~bit(x))
                    square = true;
            }
            require(square);
        }
    require(A.exceptional);
    allowances(A, 0, A.w);
}

int main() {
    int records = 0;
    while (true) {
        Model a{};
        if (!a.read())
            break;
        ++records;
        bool repeated = false;
        for (auto &b : V)
            if (Isomorphism{a, b}.equal()) {
                repeated = true;
                break;
            }
        if (!repeated)
            V.push_back(a);
    }
    printf("Records %d, representatives %zu\n", records, V.size());
    fflush(stdout);
    require(records == 3234 && V.size() == 168);
    int exceptional = 0;
    for (auto &a : V) {
        exceptional += a.exceptional;
        if(a.exceptional) allowances(a,0,a.w);
    }
    int largest = 0;
    for (auto &[p, row] : budget) {
        int total = 0;
        for (int l : p)
            total += row[l];
        require(total <= unit / 10);
        largest = max(largest, total);
    }
    printf(
        "Exceptional %d, overlap nodes %llu, loss vectors %llu, profiles %zu, maximum %d/%d\n",
        exceptional, nodes, vectors_checked, budget.size(), largest, unit);
    puts("All checks passed.");
}
