// Interval certificates for Kurşungöz, Conjecture 4.
// See PROOF.md and INTERVALS.md. Use C++20, -ffp-contract=off -fno-fast-math.
// This program takes no parameters. Any inconclusive cell causes failure.
#if defined(__FAST_MATH__) || defined(NDEBUG)
#error "Build with strict arithmetic and assertions enabled"
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <map>
#include <utility>
#include <vector>
using namespace std;

// One representable value outwards after every rounded operation. All
// non-dyadic decimal constants are widened by C or by an explicit up/dn.
static_assert(numeric_limits<double>::is_iec559 && sizeof(double) == 8);
static_assert(FLT_EVAL_METHOD == 0);
static_assert(bit_cast<uint64_t>(1.0) == 0x3ff0000000000000ULL);
struct Split {};

inline double up(double t) {
    if (!isfinite(t)) abort();
    if (t == 0) return numeric_limits<double>::denorm_min();
    return bit_cast<double>(bit_cast<uint64_t>(t) + (t > 0 ? 1 : -1));
}
inline double dn(double t) { return -up(-t); }
struct I {
    double l, h;
    I(double z = 0) : l(z), h(z) {}
    I(double l, double h) : l(l), h(h) {}
    bool bad() const { return l > h; }
    double mid() const { return (l + h) / 2; }
    double len() const { return h - l; }
    double mag() const { return max(h, -l); }
    I &cap(I b) {
        l = max(l, b.l);
        h = min(h, b.h);
        return *this;
    }
};
I C(double v) { return {dn(v), up(v)}; }
I operator+(I a, I b) { return {dn(a.l + b.l), up(a.h + b.h)}; }
I operator-(I a, I b) { return {dn(a.l - b.h), up(a.h - b.l)}; }
I operator-(I a) { return {-a.h, -a.l}; }
I operator*(I a, I b) {
    double p = a.l * b.l, q = a.h * b.l, r = a.l * b.h, s = a.h * b.h;
    return {dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s)))};
}
I operator/(I a, I b) {
    if (!(b.l > 0)) throw Split{};
    return a * I{dn(1 / b.h), up(1 / b.l)};
}
I root(I a) {
    assert(a.h >= 0);
    return {max(0., dn(sqrt(max(0., a.l)))), up(sqrt(max(0., a.h)))};
}
I sq(I a) {
    double x = a.mag(), y = max(0., max(a.l, -a.h));
    return {max(0., dn(y * y)), up(x * x)};
}
I nonneg(I a) { return {max(0., a.l), max(0., a.h)}; }
I fourth(I a) { return sq(sq(a)); }
I raise(I a, int j) { return sq(a) * a * (j == 2 ? root(a) : I(1)); }
// H(x)=((1-x)^(-r)-1)/x, increasing
I slope(I x, int j) {
    I y = 1 - x;
    if (j == 1) return (1 + y + sq(y)) / (sq(y) * y);
    I v = root(y);
    return (1 + v + y + y * v + sq(y) + sq(y) * v + y * sq(y)) / ((1 + v) * sq(y) * y * v);
}
// Bound J^r times the local cost. The first three inputs are delta,D,B
// divided by the normalizer, the next three are the undivided quantities.
// strength accounts for any further division of the phase contribution.
// h4 is already divided by the entire normalizer. inv is 1/Q and ratio is J.
I local_error(int j, I dD, I DV, I KB, I ds, I Vs, I Bs, I h4, I inv, I ratio, I strength) {
    I a0[24];
    a0[1] = dD;
    a0[2] = (ds * dD - DV) / 2;
    a0[3] = (ds * a0[2] - Vs * dD - 3 * KB) / 3;
    for (int i = 4; i < 24; i++)
        a0[i] = (ds * a0[i - 1] - Vs * a0[i - 2] - 3 * Bs * a0[i - 3]) / i;
    // Truncated Gaussian moment ratios never exceed the squared cutoff.
    I z = inv.h, out(0), fac(1);
    for (int i = 4; i < 24; i += 2) {
        I w = min(30.25, ((j + i + 1) * z).h);
        I delta = root(sq(a0[i]) + w * sq(a0[i + 1]));
        out = out + (i >= 20 ? 2 : 1) * delta * fac;
        fac = fac * w;
    }
    out = out * strength * raise(ratio.h, j);
    if (h4.h > 0) {
        I adj = 1 - I(Vs.h) * (Vs.h > 0 ? inv.h : inv.l);
        if (adj.l <= 0) throw Split{};
        I inv2 = z / (1 - I(Vs.h) * z);
        I f(1), u(1);
        for (int i = 1; i <= 7; i++) {
            f = f * (min(30.25, ((j + 2 * i + 3) * inv2).h) / C(39.4));
            u = u + f * (i == 7 ? C(4.4) : I(1)) * 2 / (i + 2);
        }
        out = out + h4 * u * raise(ratio.h / adj, j);
    }
    return out * (j == 1 ? C(2.548) : C(5.985));
}

// Certificate U applies with p0=32 to the entire induction, including
// p<32 with the required auxiliary Gaussian variance.
namespace uniform_case {
constexpr int dim = 7;
using Cell = array<I, dim>; // z, beta, v=(a-1)/p (or q for a=1), h, D, B, t
long long total = 0, ok = 0, edges = 0;
int maxd = 0;
constexpr double p0 = 32;
constexpr double GA[3] = {0, .001, .0023};
constexpr double CA[3] = {0, 16, 17};
constexpr double CB[3] = {0, 13, 14};
constexpr double Bcap[10] = {.00878, .00172, .00267, .0034, .00458,
                             .00552, .00608, .0064,  .0066, .00878};
const double INF = 10000;
// Contract the cell using necessary conditions. INF signifies exclusion
// or an established positive margin. A nonpositive answer requires a split.
double eval(Cell &c, int a) try {
    ++total;
    I z = c[0], b = c[1], v = c[2], h = c[3], D = c[4], B = c[5], t = c[6];
    bool one = a == 1;
    I rz = one ? I(1) : 1 / (1 - z);
    I q = one ? v : v * z * rz;
    b.cap({0, (1 / (1 + q)).h});
    if (b.bad()) return INF;
    if (b.l > 0) {
        double qmax = ((I(1) - b.l) / I(b.l)).h;
        if (one)
            v.cap({0, qmax});
        else if (z.l > 0)
            v.cap({0, (I(qmax) * (1 - z) / z).h});
        if (v.bad()) return INF;
        q = one ? v : v * z * rz;
    }
    I alpha = nonneg(1 - b);
    I y = one ? b * q : b * v * rz;
    y.cap({0, 1});
    if (y.bad()) return INF;
    I rem = 1 - y;
    if (one) {
        h.cap({0, (1 / (1 + 2 * q)).h}); // h = 6 loss - 2 in the singleton case
        if (b.h < 1) h.cap({(3 / (1 + alpha) - 2).l, 1});
    } else
        h.cap({(v * (.5 - z)).l, (1 - v * (.5 + z)).h});
    if (h.bad()) return INF;
    I s0 = 1 / (1 + z);
    I loss = (h + 2 * z) / ((1 + z) * (1 + 2 * z));
    I delta = one ? -loss : (1 - z) * s0 / 2 - b * loss; // delta normalized by beta for one
    I ds = one ? b * delta : delta;
    if (!one) {
        I ac = nonneg(alpha - b * q);
        I low = ac / (1 + z) - rem / 2;
        I den = z * rem + ac;
        I high = den.l > 0 ? rem * (ac - z * rem) / (2 * den) : I(-.5, .5);
        ds.cap({max(-rem.h / 2, low.l), min(rem.h / 2, high.h)});
        if (ds.bad()) return INF;
        delta = ds;
    }
    I s = .5 + ds;
    s.cap({0, s0.h});
    if (s.bad()) return INF;
    I gap = (alpha + z) * loss - z * s0; // (alpha+z) times the Jensen gap divided by beta
    if (gap.h < 0) return INF;
    gap = nonneg(gap);
    I w = (1 - s) * gap;
    // Both expressions give upper bounds only. A gap between the
    // expressions does not exclude the cell.
    I var(0, (s * loss).h); // variance divided by beta
    if (z.l > 0) var.cap({0, (w / z).h});
    if (var.bad()) return INF;
    // Parent variance bounds from singleton mass and Jensen gap.
    I star = nonneg(1 - b * (2 - h));
    I corr = 1 - sq(b) * q * (1 + 7 * q) / 2;
    I r0 = corr + star * (C(.8) + (C(.2) + h) * star);
    double R = max((1 - q).l, r0.l);
    double coe = max(alpha.h, (z * (1 + alpha) / (1 + z)).h);
    if (coe > 0) R = max(R, (corr + gap * (alpha + z) / (2 * I(coe))).l);
    // For a=1 D and B are divided by beta. Otherwise neither is scaled.
    if (one) {
        I X = q / 12 + C(.192) * loss;
        I top = q / 6 + 2 * C(.192) * loss;
        if ((b * X).h <= dn(1. / 12)) top = top - b * (sq(q) / 12 + 12 * sq(X));
        if (b.l > 0) top.h = min(top.h, ((1 - sq(y)) / (12 * b)).h);
        D.cap({(-q / 12).l, top.h});
        if (b.l > 0) {
            I H = sq(s) * (1 - s) / (2 - s);
            D.cap({((I(1) / 12 - H) / b - var - C(.037) * q).l,
                   ((I(1) / 12 - H) / b + w / sq(2 - s)).h});
            D.cap({((I(1) / 12 - C(.172) * s) / b - C(.037) * q).l, top.h});
        }
        I bc = (b * sq(loss) + var) / 6;
        B.cap({0, min(bc.h, up(.0104))});
        if (b.l > 0) B.cap({0, (C(.00172) / b).h});
    } else {
        I H = sq(s) * (1 - s) / (2 - s);
        I C0 = z * sq(s0) / (1 + 2 * z);
        I m0 = (1 - sq(y)) / 12;
        if (z.l > 0) {
            I S = I(min(dn(.192), dn(1.25 * z.l)), min(up(.192), up(1.25 * z.h)));
            I lb = C0 * rem + S * (ds - (1 - z) * rem * s0 / 2);
            D.cap({-1, (m0 - sq(nonneg(lb)) / C0).h});
            D.cap({(I(1) / 12 - H - var * b - C(.037) * y).l,
                   (I(1) / 12 - H + b * w / (z * sq(2 - s)) + C(.012) * y).h});
        }
        double ub = min({(C(.114) * rem).h, (C(.172) * (.5 * rem + ds)).h, (.5 * rem - ds).h});
        D.cap({(m0 - I(ub) * rem - y * rem / 4).l, m0.h});
        B.cap({0, min(up(Bcap[min(a, 9)]), ((sq(ds) + var * b) / 6).h)});
    }
    if (D.bad() || B.bad()) return INF;
    I vs = one ? b * D : D, ks = one ? b * B : B;
    // Here L,J0,X and h4 are divided by beta (a=1) or d (a>1).
    I J0, L, scale = one ? I(1) : z * rz;
    if (!one) {
        I small = (.5 + 3 * z) * y * b * q;
        L = (3 - 3 * y + sq(y) - small) / 36;
        R = max(R, ((1 - v - q) * sq(rem) + 36 * (v * L + q * D)).l);
        J0 = ((2 - y) * (b * rz - 1) + small) / 36;
    } else
        J0 = (2 - y) / 36;
    R = max(0., R);
    I X = C(.4) * D * scale + C(.6) * J0 + C(.22) * L;
    I tmin = C(.6) + C(.4) * R + C(2.34) * nonneg(p0 * q - 1);
    t.cap({0, (1 / tmin).h});
    if (t.bad()) return INF;
    c = {z, b, v, h, D, B, t};
    I den = 1 + (C(.38) * R - C(.6)) * t;
    if (den.l <= 0) return -INF;
    I J = C(.78) / den; // upper only
    I inv = 36 * t * q * J;
    inv.h = min(inv.h, (I(36) / (p0 - 1)).h);
    inv.l = 0;
    J.l = 0;
    I h4 = one ? I(0) : (1 - 2 * y + 2 * sq(y) - sq(y) * y + fourth(y) / 5) / 2880;
    if (!one) h4.h = min(h4.h, (I(1) / 2880).h);
    // Compare each normalized payment to its cost for both orders.
    double low = INF;
    for (int j = 1; j <= 2; j++) {
        I base = one ? 1 + rem + sq(rem) + rem * sq(rem)
                     : 1 + (1 - v) * b * rz * (1 + rem + sq(rem) + rem * sq(rem));
        I coef = one ? fourth(rem) : (1 - v) * fourth(rem);
        I arg = 36 * t * (one ? y : v) * X;
        if (arg.h >= .97) return -INF * arg.h;
        I hp = I(slope(arg.l, j).l, slope(arg.h, j).h);
        I pay = base - t * (coef * 36 * X * hp + (C(CA[j]) + C(CB[j]) * b) * scale * delta);

        I loc = local_error(j, delta, D, B, ds, vs, ks, h4, inv, J, scale) / C(GA[j]);
        low = min(low, pay.l - loc.h);
    }
    return low;
} catch (Split &) {
    return -INF;
}

void show(Cell c, int a) {
    printf("a=%d : ", a);
    for (auto x : c)
        printf("[%.10g,%.10g] ", x.l, x.h);
    puts("");
    fflush(stdout);
}
constexpr long long lim = 500000;
long long failed = 0;

// The split heuristic affects cost only. Both closed halves must pass.
int visit(Cell c, int a, int depth, double margin) {
    maxd = max(depth, maxd);
    ++edges;
    if (margin > 0) {
        ++ok;
        return 1;
    }
    if (depth > 80 || edges > lim) {
        if (!failed++) show(c, a);
        return 0;
    }
    double best = -1e30;
    int k = -1;
    Cell A, B;
    double r = 0, s = 0;
    double weights[] = {16, 2, 1.1, 1, 8, 90, 1.2}, w = 0;
    for (int i = 0; i < dim; i++)
        w = max(w, c[i].len() * weights[i]);
    for (int i = 0; i < dim; i++) {
        if (c[i].len() * weights[i] <= max(1e-10, w * .015)) continue;
        Cell m = c, n = c;
        m[i].h = n[i].l = c[i].mid();
        assert(c[i].l <= m[i].h && m[i].h <= c[i].h);
        double x = eval(m, a), y = eval(n, a);
        // Prefer to remove a wide uncertainty even if one child's lower endpoint is unchanged.
        double cap = max(1., -margin * .28);
        double v = .45 * min(x, y) + .55 * min(cap, max(x, y)) +
                   .01 * (1 + abs(margin)) * weights[i] * c[i].len() / w;
        if (v > best) {
            k = i;
            best = v;
            A = m;
            B = n;
            r = x;
            s = y;
        }
    }
    if (k == -1) {
        if (!failed++) show(c, a);
        return 0;
    }

    if (!visit(A, a, depth + 1, r)) return 0;
    return visit(B, a, depth + 1, s);
}

bool check() {
    for (int a = 0; a <= 15; a++) {
        // a=0 represents all a>=16 simultaneously, via z=1/a.
        Cell c = {a == 1 ? I(1)
                  : a    ? I(1) / a
                         : I(0, 1. / 16),
                  I(0, 1),
                  I(0, 1),
                  I(0, 1),
                  I(dn(-.1), up(.4)),
                  I(0, .011),
                  I(0, 1.7)};
        if (a != 1) {
            c[4] = I(dn(-.04), up(.084));
            c[5] = I(0, up(Bcap[min(9, a)]));
        }
        double bound = eval(c, a);
        if (!visit(c, a, 0, bound)) return false;
    }
    printf("U passed all 16 cases, %lld leaves, maximum depth %d, %lld evaluations\n", ok, maxd,
           total);
    fflush(stdout);
    return true;
}
} // namespace uniform_case

// Certificate F uses the actual nonsingleton shape, p<=31, p0=12.
namespace shape_case {
using Type = vector<int>;
using Table = array<I, 4>;
struct Sample {
    Table V = {}, K = {};
    Table vp = {}, kp = {}; // polynomial in singleton count
};
struct Branch {
    int a;
    int h; // a*multiplicity or 1
    I delta0, deltaInf, L1, L2;
    Table dp, bp; // polynomials in r=n/N; data divided by 1/N for singleton
};
struct Shape {
    Type A;
    int p, n;
    Table vp, kp;
    vector<Branch> edges;
    I prod;
};
map<Type, Sample> sam;
constexpr int P0 = 12;
constexpr double gammaB[] = {0, .00057, .00130};
Table interpolate(Table X) {
    I U = (X[2] - 2 * X[1] + X[0]) / 2;
    I W = (X[3] - 3 * X[2] + 3 * X[1] - X[0]) / 6;
    return {X[0], X[1] - X[0] - U + 2 * W, U - 3 * W, W};
}
Table normalize(Table A, int n, int d) {
    // multiply by N^-d, replace s/N by 1-r, 1/N by r/n
    if (d == 2) return {A[2], A[1] / n - 2 * A[2], A[2] - A[1] / n + A[0] / (n * n), 0};
    return {A[3], A[2] / n - 3 * A[3], 3 * A[3] - 2 * A[2] / n + A[1] / (n * n),
            -A[3] + A[2] / n - A[1] / (n * n) + A[0] / (n * n * n)};
}
I poly(const Table &A, I r) { return A[0] + r * (A[1] + r * (A[2] + r * A[3])); }
// Sorted nonsingleton lengths form the key. The four samples use
// h=0,...,3 singletons and the exact conditional moment recurrences.
Shape build(const Type &A, int p) {
    int n = int(A.size()) + p;
    Shape sh{A, p, n, {}, {}, {}, I(1)};
    Sample state;
    for (int a : A)
        sh.prod = sh.prod * a;
    for (int h = 0; h < 4; h++) {
        int N = n + h;
        for (int i = -1; i < (int)A.size();) {
            int a = i < 0 ? 1 : A[i], c = 1;
            if (i < 0)
                c = h;
            else
                while (i + c < (int)A.size() && A[i + c] == a)
                    c++;
            if (c) {
                const Sample *ch = &state;
                if (a > 1) {
                    Type B = A;
                    B.erase(B.begin() + i);
                    ch = &sam.at(B);
                }
                I shift = I(h * (a - 1)) / (2 * (a + 1));
                for (int b : A)
                    shift = shift + I(b * (a - b)) / (2 * (a + b));
                I w = I(c * a) / N;
                I L = I((a - 1) * (6 * N * N - 6 * N * a + 2 * a * a - a - 6)) / 72;
                I vc = ch->V[h - (a == 1)] + L;
                state.V[h] = state.V[h] + w * (vc + sq(shift));
                state.K[h] =
                    state.K[h] + w * (ch->K[h - (a == 1)] + shift * (vc / 2 + sq(shift) / 6));
            }
            i = i < 0 ? 0 : i + c;
        }
    }
    I cubic = interpolate(state.V)[3];
    assert(cubic.l <= 0 && cubic.h >= 0);
    state.vp[0] = state.V[0];
    // recover exact quadratics from three values
    state.vp[2] = (state.V[2] - 2 * state.V[1] + state.V[0]) / 2;
    state.vp[1] = state.V[1] - state.V[0] - state.vp[2];
    state.kp = interpolate(state.K);
    sam.emplace(A, state);
    sh.vp = normalize(state.vp, n, 2);
    sh.kp = normalize(state.kp, n, 3);
    for (int i = -1; i < (int)A.size();) {
        int a = i < 0 ? 1 : A[i], c = 1;
        if (i >= 0)
            while (i + c < (int)A.size() && A[i + c] == a)
                c++;
        Branch br{a, a * c, 0, 0, 0, 0, {}, {}};
        for (int b : A)
            br.delta0 = br.delta0 + I(b * (a - b)) / (2 * (a + b));
        br.deltaInf = I(a - 1) / (2 * (a + 1));
        int d = a - 1;
        br.L1 = I(-d * a) / (12 * n);
        br.L2 = I(d * (2 * a * a - a - 6)) / (72 * n * n);
        Table D = state.vp, B = state.kp;
        if (i < 0) {
            // V(s)-V(s-1), K(s)-K(s-1)
            br.dp = {2 * D[2], (D[1] - D[2]) / n - 2 * D[2], 0, 0};
            br.bp = normalize({B[1] - B[2] + B[3], 2 * B[2] - 3 * B[3], 3 * B[3], 0}, n, 2);
        } else {
            Type C = A;
            C.erase(C.begin() + i);
            const auto &ch = sam.at(C);
            for (int l = 0; l < 4; l++) {
                D[l] = D[l] - ch.vp[l];
                B[l] = B[l] - ch.kp[l];
            }
            br.dp = normalize(D, n, 2);
            br.bp = normalize(B, n, 3);
            br.dp[0] = br.dp[0] - I(d) / 12;
            br.dp[1] = br.dp[1] - br.L1;
            br.dp[2] = br.dp[2] - br.L2;
        }
        sh.edges.push_back(br);
        i = i < 0 ? 0 : i + c;
    }
    return sh;
}
struct Term {
    int a;
    I wt, U, L, H4, f, X, del, D, B;
};
// k=1/N, r=n/N. In the singleton term f=k, and del,D,B,X
// are divided by k. wt is the branch probability times f/k.
struct Range {
    const Shape &sh;
    int p, m = 0;
    I V, K, k, r;
    array<Term, 10> terms;
    Range(const Shape &s, I x) : sh(s), p(sh.p), k(x / sh.n), r(x) {
        V = poly(sh.vp, r);
        K = poly(sh.kp, r);
        for (const auto &br : sh.edges) {
            int a = br.a, d = a - 1;
            I y = a * k, U = nonneg(1 - y);
            I L = I(d) / 12 + r * (br.L1 + r * br.L2);
            I J0 = a == 1 ? p * (2 - y) / 36
                          : ((2 - y) * (a * p * k - d) + d * (.5 * a + 3) * sq(k)) / 36;
            I D = poly(br.dp, r), B = poly(br.bp, r);
            I X = C(.4) * D + C(.6) * J0 + C(.22) * L;
            I del = a == 1 ? br.delta0 : br.deltaInf + r * (br.delta0 / sh.n - br.deltaInf);
            I h4 = I(d) / 14400 * (1 + U + sq(U) + U * sq(U) + fourth(U));
            terms.at(m++) = {
                a, a == 1 ? nonneg(1 - r) : I(br.h), U, L, h4, a == 1 ? k : I(1), X, del, D, B};
        }
    }
};
long long nloc = 0, nsign = 0, ntrial = 0;
int maxdepth = 0;
// t varies from 0 to 1, parameterizing inverse weighted variance.
// Total payment is concave in t. Its minimum is at an endpoint.
// For costs, enclose the whole interval including the interior.
double local_check(const Range &A, I t) try {
    ++nloc;
    int p = A.p;
    I V = A.V;
    I den = C(.4) * V + C(.6) * p / 36 + C(.78) * max(P0 - p, 0) / 12;
    if (den.l <= 0) return -1e4;
    I u = t / den;
    I c = 1 + (C(.38) * V - C(.6) * p / 36) * u;
    if (c.l <= 0) return -1e4;
    I J = C(.78) / c, inv = nonneg(u * J);
    inv.h = min(inv.h, (C(.78) * u.h / (1 + (C(.38) * V - C(.6) * p / 36) * u.h)).h);
    I F1 = I(1) / den;
    double margin = 10000;
    for (int j = 1; j <= 2; j++) {
        I pay1(0), pay2(0), err(0);
        for (int i = 0; i < A.m; i++) {
            auto [a, w, U, L, h4, h, X, d, D, B] = A.terms[i];
            if (w.h == 0) continue;
            auto pay = [&](I x) -> I {
                if (p == a - 1) return I(p);
                I arg = x * X * h;
                if (arg.h >= 1) throw Split{};
                if (a == 1) {
                    I slope1(slope(arg.l, j).l, slope(arg.h, j).h);
                    return p * (1 + U + sq(U) + U * sq(U) - fourth(U) * x * X * slope1);
                }
                return p - (p - a + 1) * fourth(U) / raise(1 - arg, j);
            };
            I P1 = pay(t.l * F1), P2 = pay(t.h * F1);
            pay1 = pay1 + w * P1;
            pay2 = pay2 + w * P2;
            I cost = local_error(j, d, D, B, h * d, h * D, h * B, h4, inv, J, 1) / C(gammaB[j]);
            err = err + w * cost;
        }
        margin = min(margin, (min(pay1.l, pay2.l) - err.h) / p);
    }
    return margin;
} catch (Split &) {
    return -1.;
}

I powi(I a, int n) {
    if (!n) return 1;
    if (n == 1) return a;
    I y = sq(powi(a, n / 2));
    return n % 2 ? a * y : y;
}
// The tail, Gaussian truncation and discrete multiplier error.
// h is an admissible switching frequency in [5.5,8.5].
I tails(int j, int p, I k, I V, I Cpow) {
    I cap = powi(C(.657), p - 1) * (j == 1 ? C(2.32) : I(1));
    double best = numeric_limits<double>::max();
    for (double h = 5.5; h <= 8.5; h += .5) {
        I z = powi(I(h), j + 1);
        I value = (cap * (z - powi(5.5, j + 1)) / (j + 1) +
                   Cpow * powi(2 / (C(.978) * h), p) * z / (p - j - 1)) /
                  C(3.14159);
        best = min(best, value.h);
    }
    I v = V * (j == 2 ? root(V) : I(1));
    I H = v *
          (I(best) + Cpow * powi(C(3.142), j) * powi(k, p - j - 1) / ((j + 1) * powi(C(.34), p)));
    I a = 5.5 * root(V);
    I G = (j == 1 ? I(1) : a + 1 / a) / C(3.14159) * powi(1 / (1 + sq(a) / 2048), 1024);
    I e = (j == 1 ? C(.0266) : C(.1)) * sq(k) / V;
    return H + G + e;
}
// A lower bound at a nonnegative point.
I phi(I x) {
    I z = sq(x) / 2, t(1);
    for (int k = 7; k >= 1; k--)
        t = 1 - z * t / k;
    return t * C(.39894);
}
double sign_check(const Range &A) try {
    ++nsign;
    int p = A.p;
    I V = A.V, K = A.K, k = A.k;
    if (V.l <= 0 || k.h * p >= 1) return -1000;
    I sig = root(V), c = A.sh.prod;
    for (int i = 1; i < p; i++)
        c = c / (1 - i * k);
    I e2 = C(gammaB[2]) * p * V * sig / raise(C(.4) * V + C(.6) * p / 36, 2) +
           C(2.547) * K / (sig * V) + tails(2, p, k, V, c);
    int b = 56; // choose w=b/64
    while (b > 0 && ((1 - sq(b / 64.)) * phi(b / 64.)).l <= e2.h)
        b--;
    if (!b) return -1.;
    I t = b / 64.;
    double margin = 1;
    for (int i = 0; i < A.m; i++) {
        auto [a, w, U, L, h4, h, X, d, D, B] = A.terms[i];
        if (w.h == 0) continue;
        I v = V - h * D;
        if (v.l <= 0) return -1.;
        I sd = root(v);
        I q = (sig * t - k / 2 - I((h * d).mag())) / sd;
        if (q.l <= 0) return q.l;
        I T = (sig * t + k / 2 + I((h * d).mag())) / sd;
        I g(C(.4) * v + C(.38) * L + C(.6) * (p - a + 1) * sq(U) / 36);
        if (g.l <= 0) return -1.;
        I e = C(gammaB[1]) * (p - a + 1) * fourth(U) * v / raise(g, 1);
        e = e + C(1.197) * (K - h * B) / (sd * v) + tails(1, p, k, v, c / (a * (1 - p * k)));
        if (a > 1) e = e + local_error(1, 0, 0, 0, 0, 0, 0, h4, 1 / v, 1, 1) / sq(v);
        double p1 = (q.l * phi(q.l)).l, p2 = (T.h * phi(T.h)).l;
        margin = min(margin, min(p1, p2) - e.h);
    }
    return margin;
} catch (Split &) {
    return -1.;
}
long long misses = 0;
void show(const Shape &sh, I r) {
    if (misses++ > 12) return;
    printf("inconclusive p%d ", sh.p);
    for (int a : sh.A)
        printf("%d,", a);
    printf(" r[%.12g,%.12g]\n", r.l, r.h);
    fflush(stdout);
}
bool split_t(const Range &R, I t, int depth = 0) {
    if (local_check(R, t) > 0) return true;
    if (depth >= 4 || local_check(R, I(t.h)) <= 0) return false;
    return split_t(R, {t.l, t.mid()}, depth + 1) && split_t(R, {t.mid(), t.h}, depth + 1);
}
// No test on t can replace coverage of both r halves on failure.
bool visit(const Shape &sh, I r, bool do_sign, int depth = 0) {
    ++ntrial;
    maxdepth = max(maxdepth, depth);
    Range R(sh, r);
    if ((!do_sign || sign_check(R) > 0) && split_t(R, {0, 1})) return true;
    if (depth > 16 || r.len() < 1e-10) {
        show(sh, r);
        return false;
    }
    return visit(sh, I(r.l, r.mid()), do_sign, depth + 1) &&
           visit(sh, I(r.mid(), r.h), do_sign, depth + 1);
}

long long shapes = 0, failures = 0;
void types(Type &A, int p, int n, int u) {
    if (n) {
        for (int a = u; a <= n; a++) {
            A.push_back(a + 1);
            types(A, p, n - a, a);
            A.pop_back();
        }
    } else {
        auto sh = build(A, p);

        ++shapes;
        bool t = true;

        if (p >= 20)
            t = visit(sh, {0, 1}, true);
        else if (p >= P0) {
            I mid = I(sh.n) / ((p >= 14 ? 2 : 3) * p);
            t = visit(sh, {0, mid.h}, true);
            if (t && mid.l < 1) t = visit(sh, {mid.l, 1}, false);
        } else
            t = visit(sh, {0, 1}, false);
        if (!t) ++failures;
    }
}

bool check() {
    Type A;
    sam.emplace(A, Sample{});
    for (int p = 1; p <= 31; p++) {
        types(A, p, p, 1);
        if (failures) return false;
    }
    printf("F checked %lld shapes, %lld range calls, maximum depth %d, %lld sign and %lld local "
           "tests\n",
           shapes, ntrial, maxdepth, nsign, nloc);
    return shapes == 35470;
}
} // namespace shape_case

int main() {
    if (fegetround() != FE_TONEAREST) return 2;
    volatile double tiny = numeric_limits<double>::denorm_min();
    if (tiny + tiny == 0 || up(0) != tiny || dn(0) != -tiny) return 2;
    if (!uniform_case::check() || !shape_case::check()) return 1;
    puts("Both certificates passed.");
}
