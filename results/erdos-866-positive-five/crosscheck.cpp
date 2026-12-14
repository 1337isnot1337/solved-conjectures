#include <algorithm>
#include <cstdio>
#ifdef NDEBUG
#error "The cross-check requires assertions"
#endif
#include <cassert>
#include <cstdint>
#include <vector>
using namespace std;
using U = __uint128_t;
U bit(int v) {
    assert(0 <= v && v < 128);
    return U(1) << v;
}
int cnt(U t) { return __builtin_popcountll(t) + __builtin_popcountll(t >> 64); }
int pop(U &t) {
    assert(t);
    int j = uint64_t(t) ? __builtin_ctzll(t) : 64 + __builtin_ctzll(t >> 64);
    t &= t - 1;
    return j;
}
// Work in original, positive vertex coordinates. Positions of labels and vertices start at one.
bool bad(U labels, int L, int n) {
    for (int a = 1; a * 2 < L; a++) {
        int b = L - a;
        // The fourth vertex is <= n-1, so the second is <= n-3.
        if (b > n - 3)
            continue;
        U tri = (labels >> a) & (labels >> b) & ~(bit(b) - 1);
        while (tri) {
            int c = pop(tri) + 1;
            U edges = tri & (labels >> c);
            while (edges) {
                int d = pop(edges) + 1;
                if (edges & (labels >> d))
                    return true;
            }
        }
    }
    return false;
}
long long tab[4], cntlate, cnt5;
vector<int> e;
vector<U> edges;

bool hit(U H) {
    if (cnt(H) >= (int)e.size())
        return false;
    for (int i = 1; i < (int)e.size(); ++i)
        if (cnt(H & (bit(e[i]) - 1)) >= i)
            return false;
    for (U t : edges)
        if (!(t & H)) {
            while (t)
                if (hit(H | bit(pop(t))))
                    return true;
            return false;
        }
    return true;
}
// All possible opposite-parity pairs. Index an odd sum by (s-1)/2.
// Erase immutable included labels, then use disjoint supports or exact transversal search.
bool avoids(U H, int frozen) {
    int M = e.back(), budget = (int)e.size() - 1 - cnt(H), cap = max(64, 2 * M - 32);
    U picked = 0;
    edges.clear();
    for (int i = 0; i < (int)e.size(); i++)
        for (int j = i + 1; j < (int)e.size(); j++)
            for (int k = j + 1; k < (int)e.size(); k++) {
                int x = e[i] + e[j] - e[k], r = e[k] - e[j], s = e[k] - e[i];
                if (x + 2 * s > cap)
                    continue;
                U base = 1 | bit(r) | bit(s);
                for (int p = e.size() - 1; p >= 0; p--) {
                    // If x+v=2a+1 and x+w=2b+1, then a+b=x+e[p]-1.
                    int T = x + e[p] - 1;
                    for (int a = max(0, T - (M - s)); 2 * a < T; a++) {
                        int b = T - a;
                        if (2 * b + 1 - x > cap)
                            continue;
                        U edge = (base << a) | (base << b);
                        if (H & edge)
                            continue;
                        edge &= ~(bit(frozen) - 1);
                        if (!edge)
                            return false;
                        if (!(edge & picked)) {
                            if (--budget < 0)
                                return false;
                            picked |= edge;
                        }
                        edges.push_back(edge);
                    }
                }
            }
    sort(edges.begin(), edges.end(), [](U a, U b) { return cnt(a) < cnt(b); });
    return hit(H);
}
// Reflect labels at 92. An integer witness with sums 0..45 necessarily
// has largest summand at most 42, so reflection produces positive vertices.
void process(U labels, int t) {
    e.clear();
    U H = 0;
    for (int r = 0; r < 23; r++) {
        if (labels & bit(91 - 2 * r))
            e.push_back(r);
        if (!(labels & bit(90 - 2 * r)))
            H |= bit(r);
    }
    assert((int)e.size() - cnt(H) == t && t >= 1 && t <= 3 && int(e.size()) + t <= 9);
    ++tab[t];
    if (e.size() < 5)
        return;
    e.push_back(0);
    for (e.back() = 23; e.back() < 104; e.back()++) {
        assert(!avoids(H, 23));
        cntlate++;
    }
}
int ub[65];
int firstBranches;
// Descend through candidate labels. At even L the unknown prefix
// [1,L] contributes at most L/2 + ub[L/2] in a least counterexample.
// For the window test, enforce positive surplus at each completed pair.
void grow(int n, int L, int count, U Y, bool test) {
    if (test && L == 46) {
        process(Y, count - 23);
        return;
    }
    if (!test && L == 2 * n - 1)
        ++firstBranches;
    // Only strictly smaller even prefixes have already been checked.
    if (!test && L < 2 * n && L % 2 == 0 && count + L / 2 + ub[L / 2] <= n + ub[n])
        return;
    assert(L);
    if (!test || L % 2 == 0 || count >= (2 * n - L + 1) / 2 + 1)
        grow(n, L - 1, count, Y, test);
    U next = Y | bit(L - 1);
    if ((!test || L % 2 == 0 || count + 1 >= (2 * n - L + 1) / 2 + 1) && !bad(next, L, n))
        grow(n, L - 1, count + 1, next, test);
}
// Check the obstruction just below the claimed range, directly on five vertices.
void boundary() {
    bool present[25] = {};
    for (int i = 1; i <= 24; ++i)
        present[i] = true;
    for (int i : {3, 9, 11, 12, 15, 17})
        present[i] = false;
    for (int a = 1; a <= 24; ++a)
        for (int b = a + 1; b <= 24; ++b)
            for (int c = b + 1; c <= 24; ++c)
                for (int d = c + 1; d <= 24; ++d)
                    for (int f = d + 1; d + f <= 24; ++f) {
                        assert(!(present[a + b] && present[a + c] && present[a + d] &&
                                 present[a + f] && present[b + c] && present[b + d] &&
                                 present[b + f] && present[c + d] && present[c + f] &&
                                 present[d + f]));
                    }
}

int main() {
    boundary();
    for (int n = 1; n <= 64; n++) {
        if (n < 13)
            ub[n] = n;
        else
            for (int f : {1, 2, 3, 5, 8, 13, 21, 34, 55})
                ub[n] += n >= f;
    }
    for (int n = 13; n <= 64; n++) {
        firstBranches = 0;
        grow(n, 2 * n, 0, 0, false);
        assert(firstBranches == 2);
    }
    puts("Positive graph proof of the base complete.");
    grow(46, 92, 0, 0, true);
    printf("window %lld %lld %lld late %lld\n", tab[1], tab[2], tab[3], cntlate);
    for (int M = 23; M <= 103; M++)
        for (int r = 3; r < M; r++)
            for (int q = 2; q < r; q++)
                for (int p = 1; p < q; p++) {
                    e = {0, p, q, r, M};
                    assert(!avoids(0, 0));
                    cnt5++;
                }
    printf("fifths %lld\n", cnt5);
}
