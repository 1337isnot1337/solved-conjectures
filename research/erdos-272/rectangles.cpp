// Finite inequalities used in RECTANGLES.md. C++17, no input or data files.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

namespace {
using std::max;
using std::min;
constexpr int limit = 399;
constexpr int cutoff = 61;

int pairs(int n) { return n * (n - 1) / 2; }
// This is the first size forbidden by the quantitative proposition.
int target(int N) { return pairs(N) + 2; }
int square_bound(int m) { return (m + 2) * (m + 2) / 4; }
void require(bool ok, const char* name, int index) {
    if (!ok) {
        std::cerr << "Failed " << name << " at " << index << '\n';
        std::exit(1);
    }
}

// Largest number of length >= a intervals on v points through a common point.
int stock(int v, int a) {
    int count = 0;
    for (int i = a; i <= v; ++i) count += min(i, v + 1 - i);
    return count;
}
int inventory(int N) {
    int count = 0;
    for (int d = 1; 3 * d < N; ++d) count += stock(1 + (N - 1) / d, 4);
    return count;
}

void sieve() {
    int worst = 0, last = 0, other = 0;
    std::vector<int> primes;
    int millionths = 1000000 / 128 + 1;
    for (int m = 0; m < 512; ++m) {
        bool prime = m >= 2;
        for (int d = 2; d * d <= m; ++d) if (m % d == 0) prime = false;
        if (prime) {
            primes.push_back(m);
            if (m <= 128) millionths += 1000000 / (m * m) + 1;
        }
        int excess = square_bound(m) - pairs(m);
        for (int p : primes) excess += pairs((m + p - 1) / p);
        if (m >= 2) {
            int shifted = square_bound(m+1) - 5 - pairs(m);
            for (int p : primes) shifted += pairs(m / p);
            other = max(other, shifted);
        }
        worst = max(worst, excess);
        if (excess > 0) last = m;
    }
    require(millionths < 460000, "prime sum", millionths);
    require(worst == 23 && other == 7 && last == cutoff, "sieve", worst);
    std::cout << "Prime sum upper bound in millionths " << millionths
              << ", maximum sieve excesses " << worst << " and " << other << ", last positive " << last << '\n';
}

// Use the actual three lengths of the profile in the sieve. This also
// bounds the loss for a single avoiding step (section 5 of the proof).
void small_sieve() {
    std::vector<int> primes;
    for (int x = 2; x <= cutoff; ++x) {
        bool prime = true;
        for (int d = 2; d*d <= x; ++d) if (x % d == 0) prime = false;
        if (prime) primes.push_back(x);
    }
    int worst = 0, unshifted = 0;
    for (int l = 0; l <= cutoff; ++l)
    for (int k = 0; k+l <= cutoff; ++k)
    for (int c = 0; k+l+c <= cutoff; ++c) {
        int m = k+l+c;
        int q = pairs(m);
        for (int p : primes)
            q -= pairs(l/p + k/p + (c+p-1)/p);
        if (c == 0) unshifted = max(unshifted,square_bound(m)-q);
        worst = max(worst,(l+1)*k+(k+1)*c+1-q);
        if (l == 0) require(k*c <= q,"endpoint",m);
        else require(k*(l+c+1) - (k>0) <= q + (l+1)/2,"interior",m);
    }
    require(worst <= 12 && unshifted <= 12,"per-step bound", worst);
    std::cout << "Small sieve maxima " << worst << " and " << unshifted << '\n';
}

// Every pair of distinct APs of the same step must meet. For each step,
// count the surviving progressions through a best single point.
using Mask = unsigned;
Mask bit(int x) { return 1u << x; }
int size(Mask x) { return __builtin_popcount(x); }
int first(Mask x) { return __builtin_ctz(x); }  // called on nonempty masks only

int templates(int N, int budget) {
    require(N <= 31 && budget <= 20, "template size", N);
    std::vector<std::vector<Mask>> progressions;
    for (int d = 1; 3 * d < N; ++d) {
        progressions.emplace_back();
        for (int start = 0; start + 3 * d < N; ++start) {
            Mask A = 0;
            for (int v = start; v < N; v += d) {
                A |= bit(v);
                if (v >= start + 3 * d) progressions.back().push_back(A);
            }
        }
    }
    int result = 0;
    for (int x = 0; x < N; ++x)
    for (int y = x + 1; y < N; ++y)
    for (int z = y + 1; z < N; ++z)
    for (int p = 0; p < N; ++p) {
        if (p == y || p == z) continue;
        const bool triangle = (p == x);
        const Mask B = bit(x) | bit(y) | bit(z);
        const Mask base = B | bit(p);
        Mask edge[3], bad[3] = {};
        int vertices[3] = {x,y,z};
        for (int i = 0; i < 3; ++i) {
            edge[i] = triangle ? (B ^ bit(vertices[i])) : (bit(p) | bit(vertices[i]));
            int a = first(edge[i]);
            int b = first(edge[i] ^ bit(a));
            for (int v = 0; v < N; ++v) if (!(base & bit(v))) {
                if (a + b != 2*v && a + v != 2*b && b + v != 2*a) bad[i] |= bit(v);
            }
        }
        std::array<int,21> total{};
        for (const auto& line : progressions) {
            int hits[31][21] = {};
            for (Mask A : line) {
                int cost = !triangle && !(A & B);
                for (int i = 0; i < 3; ++i) {
                    if (!(A & edge[i])) cost += 1 + N - size(A | base);
                    if ((A & edge[i]) == edge[i]) cost += size(A & bad[i]);
                }
                if (cost <= budget)
                    for (Mask m = A; m; m &= m-1) ++hits[first(m)][cost];
            }
            for (int b = 0; b <= budget; ++b) {
                int through = 0;
                for (int v = 0; v < N; ++v) {
                    if (b) hits[v][b] += hits[v][b-1];
                    through = max(through,hits[v][b]);
                }
                total[b] += through;
            }
        }
        for (int b = 0; b <= budget; ++b) result = max(result,total[b]-b);
    }
    return result;
}

// prefix[i][j] counts coprime pairs in [1,i] x [1,j].
int prefix[limit+1][limit+1];
int inside(int a, int b) {
    // Number of unordered coprime pairs in (a,b].
    return (prefix[b][b] - 2*prefix[a][b] + prefix[a][a] - (a==0 && b>0)) / 2;
}
int initial(int l, int k) {
    return inside(0,l) + inside(0,k) + prefix[l][k];
}

// positive[l][r][a] bounds the contribution of a line with a positive
// avoider and all avoiders of length >= a. Entries are truncated below at 0.
std::vector<int> positive[limit+1][limit+1];
// For d=1 and small lines, also charge a minus the number of actual
// pairs against this one step. All other steps use the unweighted table.
int weighted[cutoff+1][cutoff+1][cutoff+1];
void rectangles() {
    for (int i = 1; i <= limit; ++i)
    for (int j = 1; j <= limit; ++j)
        prefix[i][j] = prefix[i-1][j] + prefix[i][j-1] - prefix[i-1][j-1]
                     + (std::gcd(i,j) == 1);
    for (int l = 0; l <= limit; ++l)
    for (int r = 4; l+r <= limit; ++r) {
        auto& bound = positive[l][r];
        bound.resize(r+1);
        // The sieve permits ignoring all profiles with m > cutoff.
        for (int k = 0; k <= r && l+k <= cutoff; ++k)
        for (int s = (l+r>cutoff ? max(4,r+l+k-cutoff) : 4); s <= r; ++s) {
            const int h = max(k,s);
            if (l+k+r-h > cutoff) continue;
            auto tail = [h,r](int i) { return prefix[i][r] - prefix[i][h]; };
            int fixed = initial(l,k) + inside(h,r) + tail(l);
            if (k > s) fixed += tail(k) - tail(s);
            for (int w = 0; w <= min({k,s-1,r-4}); ++w) {
                if (k > w && l+k < 3) continue;
                const int A = (l+1)*(k-w) + (w+1)*(r-s+1);
                const int H = fixed + tail(w);
                int unused = (w==0 && k>0);
                for (int x = max(1,s-3); x <= w; ++x)
                for (int y = s+1; y <= min(r,x+4); ++y)
                    unused += (std::gcd(x,y)>1);
                int cap = min(r-w,s);
                int delta = A-H-unused;
                bound[cap] = max(bound[cap],delta);
                if (l+r <= cutoff) for (int a = 4; a <= cap; ++a)
                    weighted[l][r][a] = max(weighted[l][r][a],delta-max(0,a-(s-w)));
            }
        }
        for (int a = r-1; a >= 4; --a) bound[a] = max(bound[a], bound[a+1]);
    }
}

// The exceptional endpoint tests fix one shortest avoider and all actual
// pairs. For a fixed step, count only long members meeting all of them.
int refinement(int n, int a, const std::array<int,limit+1>& delta) {
    require(n <= 60 && a <= 6, "refinement range", n);
    int best = 0;
    for (int e = 1; (a-1)*e < n; ++e)
    for (int p = 1; p+(a-1)*e <= n; ++p) {
        // Smallest avoider consists of p, p+e, ..., p+(a-1)e.
        std::array<bool,61> in{};
        for (int i = 0; i < a; ++i) in[p+i*e] = true;
        for (unsigned mask = 0; mask < bit(a); ++mask) {
            int total = pairs(n) + size(mask);
            for (int d = 1; 2*d <= n; ++d) {
                int missing = 0;
                for (int x = d; x <= n; x += d)
                for (int y = x+d; y <= n; y += d)
                    if (!in[x] && !in[y] && std::gcd(x,y) == d) ++missing;
                std::array<int,61> counts{};
                for (int x = 0; x+3*d <= n; ++x) {
                    bool hit = false;
                    for (int y = x; y <= n; y += d) {
                        hit |= in[y];
                        if (!hit || y-x < (x == 0 ? 3 : a-1)*d) continue;
                        bool ok = true;
                        if (x>0) for (int i = 0; i < a; ++i) if (mask & bit(i)) {
                            int v = p+i*e;
                            if (v < x || v > y || (v-x)%d) ok = false;
                        }
                        if (ok) for (int z = x; z <= y; z += d) ++counts[z];
                    }
                }
                int through = *std::max_element(counts.begin(), counts.end());
                total += min(delta[d],through-missing);
            }
            best = max(best,total);
        }
    }
    return best;
}

int refinements = 0;
int rooted(int N) {
    int n = N-1, all = inventory(N), worst = 0;
    for (int L = 0; 2*L <= n; ++L) {
        int R = n-L;
        for (int a = 4; a <= max(R,1+n/2); ++a) {
            if (n > cutoff && n/(a-1)==1) continue; // section 6
            int base = a + pairs(n);
            int upper = base + all - pairs(n-a);
            if (upper < target(N)) {
                worst = max(worst, upper);
                continue;
            }
            int total = base;
            std::array<int,limit+1> delta{};
            int adjusted = 0;
            for (int d = 1; 3*d <= n; ++d) {
                int l = L/d, r = R/d;
                int contribution = (l>=2 && r>=2);
                if (r >= a) contribution = max(contribution, positive[l][r][a]);
                if (l >= a) contribution = max(contribution, positive[r][l][a]);
                if (d>1) contribution = max(contribution, stock(1+n/d,a) - initial(l,r));
                delta[d] = contribution;
                if (d == 1 && n <= cutoff) {
                    int first = (l>=2 && r>=2);
                    if (r >= a) first = max(first,weighted[l][r][a]);
                    if (l >= a) first = max(first,weighted[r][l][a]);
                    adjusted = contribution-first;
                }
                total += contribution;
            }
            total -= adjusted;
            if (total >= target(N) && L==0 && n<=60 && a<=6) {
                ++refinements;
                total = min(total,refinement(n,a,delta));
            }
            worst = max(worst, min(upper,total));
        }
    }
    return worst;
}
} // namespace

int main() {
    sieve();
    small_sieve();
    int runs = 0;
    for (int N = 16; N <= limit+1; ++N) {
        int gap = target(N) - inventory(N);
        require(gap > max({27,2*N-1,3*((N-1)/2)+3}), "small-member threshold", N);
        int missing = 3*N-5-gap;
        if (missing >= 0) {
            int excess = templates(N,missing) + 3*N-5 - target(N);
            require(excess < 0, "templates", N);
            std::cout << "Template excess at N=" << N << " at most " << excess << '\n';
            ++runs;
        }
    }
    rectangles();
    int worst = -1000000;
    for (int N = 16; N <= limit+1; ++N) {
        int excess = rooted(N) - target(N);
        require(excess < 0, "rooted", N);
        worst = max(worst,excess);
    }
    std::cout << runs << " template sizes, " << refinements << " endpoint refinements. Rooted sizes 16 through " << limit+1
              << ", largest upper bound minus target " << worst << '\n';
}
