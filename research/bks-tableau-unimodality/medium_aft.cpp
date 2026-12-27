// Certificate for 5<=m<=26 (m = cells below the first row), every nu |- m and every n>=n1 (see
// MEDIUM-AFT.md). Usage: medium_aft m0 m1 n1 verbose Every number that enters a bound is an outward rounded
// interval or an end of one (see ivl.h).
#include "ivl.h"
#include <functional>
#include <numeric>
#include <string>
using namespace std;
static R sin_down(R x) { return ev(mpfr_sin, x, MPFR_RNDD); }
static R abs_up(Fn f, R x) { return max(ev(f, x, MPFR_RNDU), -ev(f, x, MPFR_RNDD)); }
static R abs_down(Fn f, R x) { return max(0., max(ev(f, x, MPFR_RNDD), -ev(f, x, MPFR_RNDU))); }
// upper bounds for sin^2(w/2) and cos^2(w/2) on [a,b]
static R mxsin(R a, R b) {
  const R k = ceil(((I(a) / PI - I(1)) * I(.5)).lo());
  if (2 * k + 1 <= (I(b) / PI).hi()) return 1;
  return sq(I(max(abs_up(mpfr_sin, a / 2), abs_up(mpfr_sin, b / 2)))).hi();
}
static R mxcos(R a, R b) {
  const R k = ceil((I(a) / PI * I(.5)).lo());
  if (2 * k <= (I(b) / PI).hi()) return 1;
  return sq(I(max(abs_up(mpfr_cos, a / 2), abs_up(mpfr_cos, b / 2)))).hi();
}
// centred cardinal B-spline at y-m/2, for y>=m/2 and m>=2, where it decreases in y
static I spl_at(int m, R y) {
  if (y >= m) return I(0);
  vector<I> b(m + 1, I(0));
  b[(int)floor(y)] = I(1);
  for (int r = 2; r <= m; r++)
    for (int i = 0; i + 1 <= m; i++) {  // M_r(y-i)=((y-i)M_{r-1}(y-i)+(r-y+i)M_{r-1}(y-i-1))/(r-1)
      const I u = I(y) - I(i), w = I(r) - u;
      I s(0);
      if (b[i].hi() > 0) s += pos(u) * b[i];
      if (b[i + 1].hi() > 0) s += pos(w) * b[i + 1];
      b[i] = s / I(r - 1);
    }
  return b[0];
}
static I spl(int m, I x) {  // x>=0
  const I y = x + I(m * .5);
  return I(max(0., spl_at(m, y.hi()).lo()), spl_at(m, max(m * .5, y.lo())).hi());
}
int main(int ac, char** av) {
  ivl_init();
  need(ac == 5, "arguments");
  const int m0 = atoi(av[1]), m1 = atoi(av[2]), verb = atoi(av[4]);
  const R n1 = atoi(av[3]);
  const I half(.5);
  bool all = true;
  size_t shapes = 0;
  for (int m = m0; m <= m1; m++) {
    need(m >= 5 && m <= 26 && n1 >= 300, "range");
    // exact: multiples of 1/4
    const R N = n1 - (m + 1) / 2., Dl = 1.5 * (m - 1),
            Vv = m * (m + 1) * (2 * m + 1) / 6 + m * (m - 1) - m - m * (m - 1) * (m - 1) / 4.;
    const I iN(N), V(Vv);
    // The inner arc is |theta|<=th0, where th0 is this double.
    const R th0 = imin(PI / I(m), dec_const(18, 10) / I(Dl)).lo();
    const I Om = I(th0) * iN;
    const R Omh = Om.hi();
    // (A3)
    auto grown = [&](R s) {
      const I S(s), x = S * I(Dl) / iN;
      const I y = Exp(I(1) - S + S * I(m + 6) / (I(2) * iN)) * I(m) *
                  (I(1) + V * sq(S / iN) / I(m) * ((Expm1(x) - x) / sq(x)));
      return y.hi() <= 1;
    };
    R s1 = 1;
    while (!grown(s1)) s1 += 1 / 1024.;
    const R eta1 = (I(m) * half - I(m - 1) / I(s1)).hi();
    R sp = 1;  // the choice of s_* is free
    while (sp / 2 * tanh(sp / 2) < .5) sp += 1 / 512.;
    auto Q = [&](R T) {  // x/sin x increases on (0,pi)
      I q(1);
      for (int h = 2; h <= m; h++) {
        const R x = h * T;
        need(x < PI.lo(), "denominators on the inner arc");
        q = q * (I(x) / I(sin_down(x)));
      }
      return I(q.hi());
    };
    auto cp = [&](R s) { return I((pw(Cosh(I(s) * half), m) * Exp(V * sq(I(s) / iN) / I(8))).hi()); };
    // Integral of (A4) over the inner arc at real part s, with weight |sigma| for s>0 and w^2 for s=0.
    // For fixed j the bound E_j(T)/T^j increases in T, so everything is evaluated at the upper end of T.
    auto inner = [&](R s) {
      I sum(0);
      vector<I> e(m + 1), p(m + 1);
      const I sh = s > 0 ? Sinh(I(s) * half) : I(0), sh2 = sq(sh);
      for (R a = 0; a < Omh;) {
        const R b = min(Omh, a > 60 ? a * 1.02 : a + max(.02, min(.3, a * .02)));
        const I sg = Sqrt(sq(I(s)) + sq(I(b))), sl = Sqrt(sq(I(s)) + sq(I(a)));
        const I T((sg / (I(2) * iN)).hi()), d = I(Dl) * T, td = Tan(d), tn = td / d;
        I Ym = s > 0 ? sh / (I(s) * half) : I(1);
        if (sl.lo() > 0) Ym = imin(Ym, I(2) * Sqrt(sh2 + I(mxsin(a, b))) / sl);
        const I Y(Ym.hi()), C(Sqrt(sh2 + I(mxcos(a, b))).hi());
        const I VT = V * sq(T), k = Exp(VT * half), q = Q(T.hi()), Z = pw(Y, m), r = C / (iN * T);
        p[1] = VT * (td - d) / sq(d);
        for (int j = 2; j <= m; j++) p[j] = j == 2 ? VT * sq(tn) : p[j - 1] * d * tn;
        e[0] = I(1);
        I S(0), rj(1);
        for (int j = 1; j <= m; j++) {  // Newton's identities
          e[j] = I(0);
          for (int i = 1; i <= j; i++) e[j] += p[i] * e[j - i];
          e[j] = e[j] / I(j);
          rj = rj * r;
          S += e[j] * rj * pw(Y, m - j);
        }
        const I br = q * ((k - I(1)) * Z + k * S) + (q - I(1)) * Z;
        sum += (I(b) - I(a)) * I(br.hi()) * (s > 0 ? sg : sq(I(b)));
        a = b;
      }
      return I((I(2) * sum).hi());
    };
    // The end of the inner arc for |Re sigma|<=6 and every larger N
    const I Q0 = Q(Sqrt(sq(I(th0) * half) + sq(I(3) / iN)).hi());
    // Outer integral. Breakpoints: th0 and all zeros 2 pi j/h of sin(h theta/2), 2<=h<=m, up to pi.
    vector<R> cr{th0};
    for (int h = 2; h <= m; h++)
      for (int j = 1; 2 * j <= h; j++)
        if (gcd(j, h) == 1) cr.push_back((I(2 * j) * PI / I(h)).hi());
    sort(cr.begin(), cr.end());
    need(cr[0] == th0 && cr.back() == PI.hi(), "breakpoints");
    vector<R> x;
    for (size_t i = 0; i + 1 < cr.size(); i++) {
      const R A = cr[i], B = cr[i + 1], mid = (A + B) / 2;
      vector<R> L;
      for (R u = 0; A + u < mid; u += max(.1 * sp / N, .15 * u)) L.push_back(u);
      for (R u : L) x.push_back(A + u);
      if (mid > x.back()) x.push_back(mid);
      for (size_t u = L.size(); u-- > 1;)
        if (B - L[u] > x.back()) x.push_back(B - L[u]);
    }
    x.push_back(PI.hi());
    const int nc = x.size() - 1;
    for (int c = 0; c < nc; c++) need(x[c] < x[c + 1], "cells");
    // f = h/((h s_*/2)^2+N^2 sin^2)^{1/2} and g = the factor for dropping (h s_*/2)^2, as upper bounds
    const R NONE = 1e150;  // stands for an infinite g
    vector<D> f(m + 1), g(m + 1);
    for (int h = 1; h <= m; h++) {
      f[h].resize(nc);
      g[h].resize(nc);
      const I r = I(2) * PI / I(h);
      for (int c = 0; c < nc; c++) {
        const R A = x[c], B = x[c + 1];
        bool zero = false;  // may sin(h theta/2) vanish in the closed cell?
        for (int j = max(0, (int)floor((I(A) / r).lo())); j <= (int)ceil((I(B) / r).hi()); j++) {
          const I z = I(j) * r;
          zero = zero || !(z.hi() < A || z.lo() > B);
        }
        R sn = 0;
        if (!zero) {  // |sin| is concave on the cell, so its minimum is at an end. It is 1-Lipschitz.
          const I a = I(h) * I(A) * half, b = I(h) * I(B) * half;
          sn = max(0., min(-(-abs_down(mpfr_sin, a.hi()) + (a.hi() - a.lo())),
                           -(-abs_down(mpfr_sin, b.hi()) + (b.hi() - b.lo()))));
        }
        const I w = Sqrt(sq(I(h) * I(sp) * half) + sq(iN * I(sn)));
        f[h][c] = (I(h) / w).hi();
        g[h][c] = sn > 0 ? (w / (iN * I(sn))).hi() : NONE;
        need(f[h][c] > 0 && f[h][c] < 1e10 && g[h][c] >= 1, "outer factors");
      }
    }
    R O1 = 0, O2 = 0;
    size_t count = 0;
    string wn;
    vector<int> nu;
    auto outer = [&]() {
      const int l = nu.size();
      vector<int> h;
      for (int i = 0; i < l; i++)
        for (int j = 0; j < nu[i]; j++) {
          int b = 0;
          while (i + b < l && nu[i + b] > j) b++;
          h.push_back(nu[i] - j + b - 1);
        }
      sort(h.begin(), h.end());
      need((int)h.size() == m && h[0] == 1, "hooks");
      for (int i = 0; i < m; i++) need(h[i] <= i + 1, "order of the hooks");
      D pr(nc, 1.), q1(nc, 1e300), q2(nc, 1e300);  // product, two smallest values of g
      for (int i = 1; i < m; i++) {
        const R *fh = f[h[i]].data(), *gh = g[h[i]].data();
        for (int c = 0; c < nc; c++) {
          pr[c] *= fh[c];
          q2[c] = min(q2[c], max(q1[c], gh[c]));
          q1[c] = min(q1[c], gh[c]);
        }
      }
      R I1 = 0, I2 = 0;
      for (int c = 0; c < nc; c++) {
        need(q2[c] < NONE, "two nonzero sines in every cell");
        const R t = (x[c + 1] - x[c]) * pr[c] * q1[c];
        I1 += t;
        I2 += t * q2[c];
      }
      need(I1 < 1e100 && I2 < 1e100, "outer integral");
      O1 = max(O1, I1);
      if (I2 > O2) {
        O2 = I2;
        wn = "";
        for (int y : nu) wn += to_string(y) + ",";
      }
      count++;
    };
    function<void(int, int)> gen = [&](int r, int mx) {
      if (!r) return outer();
      for (int y = min(r, mx); y >= 1; y--) {
        nu.push_back(y);
        gen(r - y, y);
        nu.pop_back();
      }
    };
    gen(m, m);
    shapes += count;
    // s=0: everything divided by eta (eta>=1/(2N))
    const I two(ldexp(1., m)), Ol(Om.lo()), N2 = I(2) * iN;
    const I A0 = inner(0) + I(2) * two * (Q0 + I(1)) / pw(Ol, m - 3) / I(m - 3);
    const I conn = I(2) * I(sp) * two / pw(Ol, m - 1) * cp(sp) * (Q0 + I(1)),
            tail = I(2) * two * pw(Cosh(I(sp) * half), m) / pw(Ol, m - 2) / I(m - 2),
            out = I(2) * N2 * cp(sp) * I(O2);
    const I E0((A0 + N2 * (conn + tail + out)).hi());
    // s>=s_*
    vector<R> ss;
    vector<I> As;
    for (R s = sp; s <= s1 + .75; s += .25) {
      need(s <= 6, "real part");
      ss.push_back(s);
      As.push_back(I(
          (inner(s) + I(2) * two * cp(s) * (Q0 + I(1)) / pw(Ol, m - 2) / I(m - 2) + I(2) * N2 * cp(s) * I(O1))
              .hi()));
    }
    // the spline side, with lower bounds g for -M_m' at the grid points
    const R de = 1 / 512.;
    R gl = 0, w1 = 1e9, at = 0, sw = 0;
    int cells = 0;
    bool ok = E0.hi() < 1e100;
    const I pi2 = I(2) * PI;
    for (R a = 0; a < eta1; a += de) {
      const R b = a + de;  // exact
      const I dist(a <= 1 && b >= 1 ? 0. : min(fabs(1 - a), fabs(1 - b)));
      const R lo = (I(2) * spl(m - 2, I(b)) - spl(m - 2, dist) - spl(m - 2, I(1 + a))).lo();
      const R gb = (I(gl) + I(lo) * I(de)).lo();
      R gm = min(gl, gb), best;
      if (a > .3)
        gm = max(gm, ((spl(m - 1, I(fabs(a - .5))) - spl(m - 1, I(a + .5))) / I(spl(m, I(a)).hi()) *
                      I(spl(m, I(b)).lo()))
                         .lo());
      cells++;
      if (a == 0) best = lo > 0 ? (I(1) - E0 / (pi2 * I(lo))).lo() : -1;
      else if (!(gm > 0)) best = -1;
      else {
        best = (I(1) - E0 * I(b) / (pi2 * I(gm))).lo();
        R bs = 0;
        for (size_t i = 0; i < ss.size(); i++) {
          const R q = (I(1) - As[i] * Exp(-(I(ss[i]) * I(a))) / (pi2 * I(gm))).lo();
          if (q > best) best = q, bs = ss[i];
        }
        if (bs > 0 && sw == 0) sw = a;
      }
      if (!(best >= w1)) w1 = best, at = a;
      if (!(best > 0 && best <= 1)) ok = false;
      gl = gb;
    }
    all = all && ok;
    printf(
        "%s m=%d n>=%g N=%.1f nu=%zu s1=%.3f eta1=%.3f s*=%.2f | s=0: need %.3g have %.4g (inner %.3g conn "
        "%.2g tail %.2g outer %.2g at %s) switch %.2f worst margin %.4f at eta=%.3f cells=%d\n",
        ok ? "ok" : "FAIL", m, n1, N, count, s1, eta1, sp, E0.hi(),
        (I(4) * PI * (spl(m - 2, I(0)) - spl(m - 2, I(1)))).lo(), A0.hi(), (N2 * conn).hi(), (N2 * tail).hi(),
        (N2 * out).hi(), wn.c_str(), sw, w1, at, cells);
    if (verb)
      for (size_t i = 0; i < ss.size(); i++) printf("  s=%.2f A=%.4g\n", ss[i], As[i].hi());
    fflush(stdout);
  }
  printf("partitions: %zu\n%s\n", shapes, all ? "all ok" : "FAILURE");
  return all ? 0 : 1;
}
