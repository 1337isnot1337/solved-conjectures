// Outward rounded interval arithmetic on doubles.
// Call ivl_init() first. Afterwards the program stays in upward rounding mode, and lower ends are stored
// negated, so that every operation below rounds outward. Elementary functions come from MPFR, which rounds
// correctly, or from the Taylor polynomials below with explicit remainders and MPFR tables.
// Compile with -frounding-math -ffp-contract=off and without -ffast-math.
#pragma once
#include <mpfr.h>
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef double R;
typedef std::vector<R> D;
struct I {
  R n, u;  // the interval [-n,u]
  I() : n(0), u(0) {}
  I(R x) : n(-x), u(x) {}
  I(R l, R h) : n(-l), u(h) {}
  R lo() const { return -n; }
  R hi() const { return u; }
};
typedef std::vector<I> VI;
static inline void need(bool ok, const char* what) {
  if (!ok) {
    printf("FAILURE: %s\n", what);
    exit(3);
  }
}
static inline I raw(R n, R u) {
  I r;
  r.n = n;
  r.u = u;
  return r;
}
static inline I operator+(I a, I b) { return raw(a.n + b.n, a.u + b.u); }
static inline I operator-(I a) { return raw(a.u, a.n); }
static inline I operator-(I a, I b) { return raw(a.n + b.u, a.u + b.n); }
static inline I operator*(I a, I b) {
  R al = -a.n, bl = -b.n;
  if (al >= 0 && bl >= 0) return raw(a.n * bl, a.u * b.u);
  R ah = -a.u;
  return raw(std::max(std::max(a.n * bl, a.n * b.u), std::max(ah * bl, ah * b.u)),
             std::max(std::max(al * bl, al * b.u), std::max(a.u * bl, a.u * b.u)));
}
static inline I operator/(I a, I b) {
  R bl = -b.n;
  need(bl > 0, "division by an interval that is not positive");
  return raw(a.n / (a.n >= 0 ? bl : b.u), a.u / (a.u >= 0 ? bl : b.u));
}
static inline I& operator+=(I& a, I b) { return a = a + b; }
static inline I sq(I a) {
  if (-a.n >= 0) return raw(a.n * -a.n, a.u * a.u);
  if (a.u <= 0) return raw(a.u * -a.u, a.n * a.n);
  R m = std::max(a.n, a.u);
  return I(0, m * m);
}
static inline I hull(I a, I b) { return raw(std::max(a.n, b.n), std::max(a.u, b.u)); }
static inline I imin(I a, I b) { return raw(std::max(a.n, b.n), std::min(a.u, b.u)); }
static inline I imax(I a, I b) { return raw(std::min(a.n, b.n), std::max(a.u, b.u)); }
static inline I pos(I a) { return imax(a, I(0)); }
static inline I Sqrt(I a) {
  need(-a.n >= 0, "square root");
  R l = std::sqrt(-a.n);
  return I(l > 0 ? std::nextafter(l, 0.) : 0., std::sqrt(a.u));
}
static inline I pw(I a, int k) {
  I r(1);
  for (; k > 0; k--) r = r * a;
  return r;
}
// ---- MPFR
typedef int (*Fn)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
static __attribute__((noinline)) R ev(Fn f, R x, mpfr_rnd_t r) {
  static thread_local bool first = true;
  static thread_local mpfr_t a, b;
  fesetround(FE_TONEAREST);
  if (first) {
    mpfr_init2(a, 53);
    mpfr_init2(b, 53);
    first = false;
  }
  mpfr_set_d(a, x, MPFR_RNDN);
  f(b, a, r);
  R y = mpfr_get_d(b, r);
  fesetround(FE_UPWARD);
  return y;
}
static inline I inc(Fn f, I x) { return I(ev(f, x.lo(), MPFR_RNDD), ev(f, x.hi(), MPFR_RNDU)); }
static inline I dec(Fn f, I x) { return I(ev(f, x.hi(), MPFR_RNDD), ev(f, x.lo(), MPFR_RNDU)); }
static inline I Exp(I x) { return inc(mpfr_exp, x); }
static inline I Expm1(I x) { return inc(mpfr_expm1, x); }
static inline I Sinh(I x) { return inc(mpfr_sinh, x); }
static inline I Tanh(I x) { return inc(mpfr_tanh, x); }
static inline I Tan(I x) {  // on [0,pi/2)
  need(x.lo() >= 0 && x.hi() < 1.57, "tangent");
  return inc(mpfr_tan, x);
}
static inline I Cosh(I x) {  // on [0,inf)
  need(x.lo() >= 0, "cosh");
  return inc(mpfr_cosh, x);
}
static inline I Log(I x) { return inc(mpfr_log, x); }
static inline I Atan(I x) { return inc(mpfr_atan, x); }
static inline I Erfc(I x) { return dec(mpfr_erfc, x); }
static inline I Cos(I x) {  // on [0,pi]
  need(x.lo() >= 0 && x.hi() <= 3.14159, "cosine");
  return dec(mpfr_cos, x);
}
static inline I Sin(I x) {  // on [0,pi/2]
  need(x.lo() >= 0 && x.hi() <= 1.5707, "sine");
  return inc(mpfr_sin, x);
}
static I PI, LN2;
// ---- Fast logarithm and arctangent
static I lnc[129], atc[65], third, fifth, sixth, seventh;
static inline I taylor_log(I r) {  // log(1+r), |r|<=1/250
  R a = std::max(r.n, r.u), a2 = a * a, e = a2 * a2 * a2 * a * .15;
  return r * (I(1) - r * (I(.5) - r * (third - r * (I(.25) - r * (fifth - r * sixth))))) + I(-e, e);
}
static inline I ln_point(R x) {
  int e;
  R m = 2 * std::frexp(x, &e);  // x=m 2^(e-1), 1<=m<2
  int i = (int)((m - 1) * 128 + .5);
  R c = 1 + i / 128.;
  return lnc[i] + I(e - 1) * LN2 + taylor_log(I(m - c) / I(c));
}
static inline I Log1p(I x) {  // x>=0
  need(x.lo() >= 0, "log1p");
  R l = x.lo(), h = x.hi();
  return I(l < 1 / 256. ? taylor_log(I(l)).lo() : ln_point(-(-1 - l)).lo(),
           h < 1 / 256. ? taylor_log(I(h)).hi() : ln_point(1 + h).hi());
}
static inline I atan_unit(R y) {  // 0<=y<=1
  int i = (int)(y * 64 + .5);
  R c = i / 64.;
  I r = I(y - c) / (I(1) + I(y) * I(c)), s = sq(r);
  R a = std::max(r.n, r.u), a2 = a * a, e = a2 * a2 * a2 * a2 * a;
  return atc[i] + r * (I(1) - s * (third - s * (fifth - s * seventh))) + I(-e, e);
}
static inline I atan_point(R y) {
  if (y < 0) return -atan_point(-y);
  if (y <= 1) return atan_unit(y);
  I w = I(1) / I(y);
  return PI * I(.5) - I(atan_unit(w.lo()).lo(), atan_unit(std::min(1., w.hi())).hi());
}
static inline I FastAtan(I y) { return I(atan_point(y.lo()).lo(), atan_point(y.hi()).hi()); }
// ---- sin(k phi), cos(k phi) for 0<=k<=V, exact double phi, by the addition theorem from MPFR tables
struct Trig {
  VI s, c;
  void make(R phi, int V, bool cosines) {
    const int B = 64, A = V / B + 1;
    VI s1(B), c1(B), s2(A), c2(A);
    fesetround(FE_TONEAREST);
    mpfr_t p, x, y, z;
    mpfr_init2(p, 53);
    mpfr_init2(x, 96);
    mpfr_init2(y, 53);
    mpfr_init2(z, 53);
    mpfr_set_d(p, phi, MPFR_RNDN);
    auto one = [&](long k, I& S, I& C) {
      mpfr_mul_si(x, p, k, MPFR_RNDN);   // exact, since k<2^43
      mpfr_sin_cos(y, z, x, MPFR_RNDD);  // both rounded down correctly, so the next number is an upper bound
      const R l = mpfr_get_d(y, MPFR_RNDD), m = mpfr_get_d(z, MPFR_RNDD);
      S = I(l, std::nextafter(l, 2.));
      C = I(m, std::nextafter(m, 2.));
    };
    for (int k = 0; k < B; k++) one(k, s1[k], c1[k]);
    for (int k = 0; k < A; k++) one((long)k * B, s2[k], c2[k]);
    mpfr_clears(p, x, y, z, (mpfr_ptr)0);
    fesetround(FE_UPWARD);
    s.resize(V + 1);
    if (cosines) c.resize(V + 1);
    for (int k = 0; k <= V; k++) {
      int a = k / B, b = k % B;
      s[k] = s2[a] * c1[b] + c2[a] * s1[b];
      if (cosines) c[k] = c2[a] * c1[b] - s2[a] * s1[b];
    }
  }
};
static inline I mpfr_const(int (*f)(mpfr_ptr, mpfr_rnd_t)) {
  mpfr_t a;
  mpfr_init2(a, 53);
  fesetround(FE_TONEAREST);
  f(a, MPFR_RNDD);
  R l = mpfr_get_d(a, MPFR_RNDD);
  f(a, MPFR_RNDU);
  R h = mpfr_get_d(a, MPFR_RNDU);
  mpfr_clear(a);
  fesetround(FE_UPWARD);
  return I(l, h);
}
static inline void ivl_init() {
  need(fesetround(FE_UPWARD) == 0, "rounding mode");
  volatile R a = 1, b = 3;
  need(-(-a / b) < a / b, "directed rounding is inactive");
  PI = mpfr_const(mpfr_const_pi);
  LN2 = mpfr_const(mpfr_const_log2);
  third = I(1) / I(3);
  fifth = I(1) / I(5);
  sixth = I(1) / I(6);
  seventh = I(1) / I(7);
  for (int i = 0; i <= 128; i++) lnc[i] = Log(I(1 + i / 128.));
  for (int i = 0; i <= 64; i++) atc[i] = Atan(I(i / 64.));
}
static inline I dec_const(long p, long q) { return I(R(p)) / I(R(q)); }
// ---- Kernels at u>0, for u an interval of rounding width
static inline I F1(I u) { return u / Expm1(u); }
static inline I F2(I u) { return sq(u / (I(2) * Sinh(u * I(.5)))); }
static inline I F3(I u) {
  I q = Exp(-u), d = -Expm1(-u);
  return pw(u / d, 3) * q * (I(1) + q);
}
// Upper bounds for f4 and f5 on [u,inf) (see check_kernels.cpp)
static inline R F4up(I u) {
  if (u.lo() < 2.25) return dec_const(60434, 10000).hi();
  I q = Exp(-u), d = -Expm1(-u);
  return (pw(u / d, 4) * q * (I(1) + I(4) * q + sq(q))).hi();
}
static inline R F5up(I u) {
  if (u.lo() < 3.875) return dec_const(24846, 1000).hi();
  I q = Exp(-u), d = -Expm1(-u);
  return (pw(u / d, 5) * q * (I(1) + I(11) * q + I(11) * sq(q) + pw(q, 3))).hi();
}
