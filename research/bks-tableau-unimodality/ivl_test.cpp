// Compares the fast functions and tables of ivl.h with MPFR at 120 bits on random arguments.
#include "ivl.h"
#include <random>
static long bad = 0, cnt = 0;
static double wid = 0;
static void in(I v, mpfr_t x, double scale) {
  cnt++;
  if (mpfr_cmp_d(x, v.lo()) < 0 || mpfr_cmp_d(x, v.hi()) > 0) bad++;
  wid = std::max(wid, (v.hi() - v.lo()) / scale);
}
int main() {
  ivl_init();
  std::mt19937_64 g(7);
  std::uniform_real_distribution<double> U(0, 1);
  mpfr_t x, y;
  mpfr_init2(x, 160);
  mpfr_init2(y, 160);
  auto report = [&](const char* s) {
    printf("%-22s %ld checked, %ld outside, largest width %.2e\n", s, cnt, bad, wid);
    need(!bad, s);
    cnt = 0;
    wid = 0;
  };
  for (int i = 0; i < 300000; i++) {
    double a = std::ldexp(U(g), (int)(U(g) * 60) - 45);
    mpfr_set_d(x, a, MPFR_RNDN);
    mpfr_log1p(y, x, MPFR_RNDN);
    in(Log1p(I(a)), y, mpfr_get_d(y, MPFR_RNDN));
  }
  report("log1p, relative");
  for (int i = 0; i < 300000; i++) {
    double a = std::ldexp(2 * U(g) - 1, (int)(U(g) * 30) - 15);
    mpfr_set_d(x, a, MPFR_RNDN);
    mpfr_atan(y, x, MPFR_RNDN);
    in(FastAtan(I(a)), y, 1);
  }
  report("atan");
  Trig T;
  for (int i = 0; i < 40; i++) {
    double a = U(g) * 1.6;
    T.make(a, 26000, true);
    for (int k = 1; k <= 26000; k += 7) {
      mpfr_set_d(x, a, MPFR_RNDN);
      mpfr_mul_si(x, x, k, MPFR_RNDN);
      mpfr_sin(y, x, MPFR_RNDN);
      in(T.s[k], y, 1);
      mpfr_cos(y, x, MPFR_RNDN);
      in(T.c[k], y, 1);
    }
  }
  report("sine and cosine tables");
  for (int i = 0; i < 300000; i++) {
    double a = (2 * U(g) - 1) * 10, b = (2 * U(g) - 1) * 10, c = U(g) + .01;
    I r = (I(a) * I(b) - I(c)) / I(c) + sq(I(a)) + Sqrt(I(c));
    mpfr_set_d(x, a, MPFR_RNDN);
    mpfr_mul_d(x, x, b, MPFR_RNDN);
    mpfr_sub_d(x, x, c, MPFR_RNDN);
    mpfr_div_d(x, x, c, MPFR_RNDN);
    mpfr_set_d(y, a, MPFR_RNDN);
    mpfr_sqr(y, y, MPFR_RNDN);
    mpfr_add(x, x, y, MPFR_RNDN);
    mpfr_set_d(y, c, MPFR_RNDN);
    mpfr_sqrt(y, y, MPFR_RNDN);
    mpfr_add(x, x, y, MPFR_RNDN);
    in(r, x, 1e3);
  }
  report("arithmetic");
}
