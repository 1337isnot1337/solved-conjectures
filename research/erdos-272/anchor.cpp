// Finite inequalities for ANCHOR.md. C++17, no input, no floating point.
// The tests throw on failure, including when compiled with NDEBUG.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;

using Long = int64_t;
void check(bool ok) {
    if (!ok) throw runtime_error("inequality failed");
}
int pairs(int a) { return a <= 1 ? 0 : a * (a - 1) / 2; }
int ceildiv(int a, int b) { return (a + b - 1) / b; }
int goal(int n) { return pairs(n + 1) + 1; }
int stock(int n) {
    int r = 0;
    for (int d = 1; 2*d <= n; ++d) {
        int z = n/d + 2;
        r += z*z/4 - 3;
    }
    return r;
}
int min_length(int n) {
    int a = 3, r = stock(n);
    while (a <= n && a*n - pairs(a) + r <= goal(n)) ++a;
    check(a <= n);
    return a;
}

namespace sparse {
using Mask = uint32_t;
int n;
vector<Mask> steps[32];

bool ap(Mask v) {
    if (v == 0) return false;
    Mask w = v & (v - 1);
    if (w == 0) return true;
    int d = __builtin_ctz(w) - __builtin_ctz(v);
    return __builtin_popcount(v & (v >> d)) + 1 == __builtin_popcount(v);
}

// For each step, maximize the number of allowed APs at any one point.
int upper(Mask s, Mask t) {
    int total = 0;
    for (int d = 1; 2*d <= n; ++d) {
        int deg[32]{};
        for (Mask v : steps[d]) if (ap(v & s) && ap(v & t)) {
            for (Mask x = v; x; x &= x-1) ++deg[__builtin_ctz(x)];
        }
        total += *max_element(deg, deg+n+1);
    }
    return total;
}

void verify() {
    int cases = 0, largest = 0;
    for (n = 15; n <= 30; ++n) {
        for (auto& v : steps) v.clear();
        Mask full = (Mask(1) << (n+1)) - 1;
        vector<Mask> short_trace{0};
        set<Mask> pool;
        for (int a = 0; a <= n; ++a) {
            short_trace.push_back(Mask(1) << a);
            for (int d = 1; a+d <= n; ++d) {
                Mask x = Mask(1) << a;
                for (int b = a+d; b <= n; b += d) {
                    x |= Mask(1) << b;
                    short_trace.push_back(x);
                    if (b == a+d) pool.insert(x);
                    else steps[d].push_back(x);
                }
            }
        }
        int r = stock(n), threshold = goal(n) + 1 - 2*n;
        check(upper(full, full) == r);
        if (threshold > r) continue;
        int j = 0;
        while (pairs(j+2) <= r-threshold) ++j;
        check(2*j < n && n+1-j >= 3);
        for (int left = 0; left <= j; ++left) {
            Mask interval = ((Mask(1) << (n+1-j))-1) << left;
            Mask outside = full ^ interval;
            for (Mask x : short_trace) if (!(x & outside)) {
                // y=0 cannot produce a non-AP.
                for (Mask y = outside; y; y = (y-1) & outside)
                    if (!ap(x | y)) pool.insert(x | y);
            }
        }
        vector<Mask> v;
        for (Mask x : pool) if (upper(x, full) >= threshold) v.push_back(x);
        int size = int(v.size());
        largest = max(largest, size);
        vector<vector<int>> w(size, vector<int>(size));
        for (int i = 0; i < size; ++i)
            for (int k = 0; k <= i; ++k)
                if (i == k || ap(v[i] & v[k]))
                    w[i][k] = w[k][i] = upper(v[i], v[k]);

        for (int a = threshold; a <= r; ++a) {
            vector<int> deg(size), order;
            for (int i = 0; i < size; ++i) if (w[i][i] >= a) {
                for (int k = 0; k < size; ++k) deg[i] += w[i][k] >= a;
                order.push_back(i);
            }
            sort(order.begin(), order.end(), [&](int i, int k) {
                return deg[i] != deg[k] ? deg[i] > deg[k] : i < k;
            });
            vector<vector<int>> colors;
            for (int i : order) {
                auto p = find_if(colors.begin(), colors.end(), [&](const vector<int>& c) {
                    return none_of(c.begin(), c.end(), [&](int k) { return w[i][k] >= a; });
                });
                if (p == colors.end()) colors.push_back({i});
                else p->push_back(i);
            }
            check(a + int(colors.size()) <= goal(n));
            ++cases;
        }
    }
    cout << "Sparse: " << cases << " colorings, largest vertex count " << largest << endl;
}
} // namespace sparse


namespace straddle {
int D, n, profiles, detailed, tails;
vector<int> q;
bool hit(int d) {
    for (int x : q) if (d % x == 0) return true;
    return false;
}

// n >= 600. Compute a lower bound on the quadratic coefficient and
// an upper bound on the linear cost, both in units of 10^-6.
bool enough(const vector<int>& selected, int cutoff = 600, bool core = false) {
    constexpr Long scale = 1000000;
    auto up = [](Long a, Long b) { return (a+b-1)/b; };
    Long quad = 0, linear = core ? 0 : up(2*scale, D) - 3*scale/2;
    for (int x : selected) {
        quad += scale / (x*x);
        linear += 5 * up(scale, x);
        Long s = 0;
        for (int y : selected) {
            if (x < y) quad -= up(scale, x*x*y*y);
            if (x != y) s += up(scale, y);
        }
        if (selected.size() > 2) quad -= up(s*s, 3*scale*x*x);
    }
    for (int d = 2; d <= D; ++d) if (hit(d)) {
        quad -= up(scale, 2*d*d);
        linear += up(scale, d);
    }
    return quad >= 0 && cutoff*quad >= linear;
}

void process() {
    if (!hit(D)) return;
    if (n == 600) {
        bool good = enough(q);
        for (int x : q) {
            good |= enough({x});
            for (int y : q) if (x < y) good |= enough({x, y});
        }
        check(good);
        ++tails;
        return;
    }
    ++profiles;
    int total = 0, period = D;
    for (int d = 2; d <= D; ++d) if (hit(d)) {
        int v = n/d + 1;
        total += v*v/4 - 1;
    }
    for (int d = 1; 4*d <= n; ++d) total += !hit(d);

    int reserve = 0, loss = 0, best = 0;
    for (int x : q) {
        period = lcm(period, x);
        int t = 0, a = pairs(n/x - 1);
        reserve += a;
        best = max(best, a);
        for (int y : q) if (x != y) {
            int v = n/(x*y);
            t += v;
            if (x < y) reserve -= pairs(v);
            best = max(best, a + pairs(n/y - 1) - pairs(v));
        }
        loss += pairs(t);
    }
    int budget = n - n/period;
    if (total <= budget + max(best, reserve-loss/3)) return;
    ++detailed;
    int mask[600]{};
    for (int a = 1; a <= n; ++a)
        for (int i = 0; i < int(q.size()); ++i)
            if (a % q[i] == 0) mask[a] |= 1 << i;

    for (int m = 1; 2*m <= n; ++m) {
        int M = n-m, used = 0;
        for (int d = 2; d <= D; ++d) if (hit(d)) {
            int cap = 0;
            for (int b = 1; b < d; ++b) {
                bool possible = true;
                for (int x : q) if (d%x == 0 && b%x == 0) possible = false;
                if (possible) cap = max(cap, ((m+b)/d)*((M+d-b)/d)-1);
            }
            used += cap;
        }
        for (int d = 1; 2*d <= m; ++d) used += !hit(d);
        int slots = 0, paid = 0;
        for (int x = -m; x <= M; ++x) if (x)
            for (int y = x+1; y <= M; ++y) if (y) {
                int a = mask[abs(x)], b = mask[abs(y)], t = a & b;
                if (t) {
                    ++slots;
                    if (t != a && t != b) ++paid;
                }
            }
        check(used <= budget + max(best, slots-paid/3));
    }
}

// For each prime choose one power at most D, or leave it out.
void visit(int i) {
    if (i>D) {
        process();
        return;
    }
    visit(i+1);
    for (int j = 2; j < i; ++j) if (i%j == 0) return;
    for (int z = i; z <= D; z *= i) {
        q.push_back(z);
        visit(i+1);
        q.pop_back();
    }
}

void verify() {
    for (n = 15; n <= 600; ++n) {
        if (n>30) check(2*n + stock(n) <= goal(n));
        int top = (n == 600 ? 13 : n/(min_length(n)-1));
        check(top <= 22);
        for (D = 2; D <= top; ++D) visit(2);
    }
    cout << "Straddling: " << profiles << " profiles, " << detailed
         << " with positions, " << tails << " tail profiles" << endl;
}
} // namespace straddle


namespace side {
// k,l <= 5000 in the numerical envelope. For k < 100 we also
// include starts up to 20000. Retain the small entries for later use.
constexpr int X = 450, H = 1000, V = 20000;
int gain[X][X];
void drawups() {
    vector<int> phi(V+1), coprime(V+1);
    iota(phi.begin(), phi.end(), 0);
    phi[1] = 0;
    for (int p = 2; p <= V; ++p) if (phi[p] == p)
        for (int i = p; i <= V; i += p) phi[i] -= phi[i]/p;

    for (int k = 1; k <= 5000; ++k) {
        vector<int> ok(V+1,1), F(V+1);
        for (int p = 2; p <= k; ++p) if (k%p == 0 && phi[p] == p-1)
            for (int i = p; i <= V; i += p) ok[i] = 0;
        for (int i = 1; i <= V; ++i) {
            coprime[i] += ok[i];
            F[i] = F[i-1] + k+1 - phi[i] - coprime[i];
        }
        int mx = F[V];
        for (int l = V-1; l >= 0; --l) {
            if (k < 100 || l <= 5000)
                check(100LL*(mx-F[l]) <= 13LL*k*k + 100*k);
            if (k < X && l < X) gain[k][l] = max(0, mx-F[l]-(l == 0));
            mx = max(mx, F[l]);
        }
    }
}

int J[X+1], K[X][X], C[X+1][X+1], phi_sum[X+1];
void prepare() {
    for (int k = 1; k <= X; ++k) {
        for (int i = 1; i <= X; ++i)
            C[k][i] = C[k-1][i]+C[k][i-1]-C[k-1][i-1]+(gcd(k,i)==1);
        phi_sum[k] = (C[k][k]-1)/2;
        for (int d = 1; d < k; ++d) for (int e = d+1; e < k; ++e)
            if (e%d && ceildiv(k,d)*d == ceildiv(k,e)*e) ++J[k];
    }
    for (int m = 1; m < X; ++m) for (int w = 1; w < X-m; ++w)
        for (int d = 1; d <= w; ++d) {
            int b = w/d+1, z = m/d;
            K[m][w] += z-C[b][z]+C[b-1][z];
        }
}

int central(int k, int l, int j) {
    int z = 0;
    for (int v = l+1; v <= j; ++v) {
        int val = (k+1)*(v-l) - (C[k][v]-C[k][l])
                  - (phi_sum[v]-phi_sum[l]) - (l==0);
        z = max(z, val);
    }
    return z;
}

struct Profile {
    int n, m, w, h, r, u, M, a;
    int cost[X]{};

    Profile(int n_, int m_, int w_, int h_, int a_) :
        n(n_), m(m_), w(w_), h(h_), r(n-m-w-h), u(w+r), M(u+h), a(a_) {
        check(15 <= n && n < X && r >= 1);
    }

    // A is the actual progression [lo,hi] of step D avoiding the root.
    // Recount all permitted AP members, using the interval bound at
    // an adjacent pair for the non-APs.
    bool contact(int D, int lo, int hi, int y) const {
        int s = (hi-lo)/D+1;
        for (int k = 0; k <= n+1; ++k) {
            if (k == 1 || k == 2) continue;
            int total = y + s*n - pairs(s+1) - max(k-2,0);
            for (int d = 1; 2*d <= n; ++d) {
                int count[X]{};
                for (int i = -m; i <= w+1; ++i) {
                    bool meets = false, adjacent = false;
                    for (int j = i; j <= M; j += d) {
                        if (lo <= j && j <= hi && (j-lo)%D == 0) {
                            meets = true;
                            if (abs(j) == 1) adjacent = true;
                        }
                        if (j-i < 2*d || !meets) continue;
                        if (i <= 0 && j >= 0 && i%d == 0) {
                            if (j <= w) continue;
                            if (d == 1 && adjacent && j-i+1 > k) continue;
                        } else if (d > D || j < u) continue;
                        for (int b = i; b <= j; b += d) ++count[b+m];
                    }
                }
                total += *max_element(count, count+n+1);
            }
            if (total > goal(n)) return false;
        }
        return true;
    }

    // Enumerate allowed avoiding intervals of common step d.
    // If lo>hi there is no extra intersection requirement.
    int extra(int d, int lo, int hi, int D) const {
        int tally[X]{};
        for (int i = -m; i <= w+1; ++i) {
            if (i <= 0 && i%d == 0) continue;
            if (lo > hi) {
                int first = max(ceildiv(u-i,d),a-1);
                tally[(i%d+d)%d] += max(0,1+(M-i)/d-first);
                continue;
            }
            bool meets = false;
            for (int j = i; j <= M; j += d) {
                if (lo <= j && j <= hi && (j-lo)%D == 0) meets = true;
                if (meets && j >= u && j-i >= (a-1)*d) ++tally[(i%d+d)%d];
            }
        }
        int z = tally[0];
        for (int b = 1; b < d; ++b) z = max(z,tally[b]-cost[d]);
        return z;
    }


    static int refinements, witnesses, final_cases;
    void refine(int D, int baseline) const {
        ++refinements;
        for (int lo = -m; lo <= w+1; ++lo) {
            if (lo <= 0 && lo%D == 0) continue;
            for (int hi = lo+(a-1)*D; hi <= M; hi += D) if (hi >= u) {
                ++witnesses;
                int y = 0;
                for (int i = lo; i <= hi; i += D)
                    if (w+1 <= i && i <= u) ++y;
                int total = baseline-r+y;
                for (int d = 2; d <= D; ++d) total += extra(d,lo,hi,D);
                if (total <= 0) continue;
                ++final_cases;
                check(contact(D,lo,hi,y));
            }
        }
    }

    void verify() {
        int top = n/(a-1);
        int baseline = J[w+1]+K[m][w]-m-pairs(m+w)-pairs(h);
        for (int d = 1; d <= max(m+w, top); ++d) {
            int k = m/d, l = w/d, j = u/d, z = M/d;
            cost[d] = central(k,l,j);
            if (d > 1) cost[d] += k*(z-j);
            if (j > 0) for (int b = max(j+1,2); b <= z; ++b)
                if (C[j][b]-C[j][b-1] == C[l][b]-C[l][b-1]) ++cost[d];
            baseline += cost[d];
        }
        check(baseline <= 0);
        int partial = 0;
        for (int D = 2; D <= top; ++D) {
            partial += extra(D,1,0,1);
            if (baseline + partial > r-1-(r-1)/D) refine(D,baseline);
        }
    }
};
int Profile::refinements, Profile::witnesses, Profile::final_cases;

void verify() {
    drawups();
    prepare();
    int profiles = 0, largest = 0;
    for (int x = 0; x < X; ++x) {
        int z = -1000000;
        for (int m = 0; m <= x; ++m) {
            int w = x-m, v = J[w+1]+K[m][w]-m;
            for (int d = 1; d <= m; ++d) v += gain[m/d][w/d];
            z = max(z,v);
        }
        for (int h = 0; h < H; ++h) {
            int only = z-pairs(x)-pairs(h)+max(0,h-1);
            int many = only;
            for (int d = 2; d <= max(x,22); ++d) {
                int t = (x/d)*ceildiv(h,d);
                only += t;
                many += (d>22 ? t : (1+(x+1)/d)*(1+h/d));
            }
            check(only <= 0);
            for (int r = 1; r/2 < many; ++r) {
                int n = x+h+r;
                if (n < 15) continue;
                largest = max(largest,n);
                check(n < X);
                int a = min_length(n);
                if (x+r < a || h+r < a) continue;
                for (int m = 0; m <= x; ++m) {
                    ++profiles;
                    Profile(n,m,x-m,h,a).verify();
                }
            }
        }
    }
    cout << "One side: " << profiles << " profiles through n=" << largest
         << ", " << Profile::refinements << " refinements, " << Profile::witnesses
         << " witnesses, " << Profile::final_cases << " contact checks" << endl;
}
} // namespace side

#ifndef ERDOS272_ANCHOR_LIBRARY
int main() {
    sparse::verify();
    straddle::verify();
    side::verify();
}
#endif
