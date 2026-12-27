// Interval check of the majorants for f4 and f5 in LARGE-TILT.md, Section 1.
#include "ivl.h"
#include <functional>
// f_k = (u/(1-q))^k q A(q) with q=e^{-u}. The factor u/(1-q) increases and q decreases.
static I f(int k, I u) {
  const I q = Exp(-u), x(I(u.lo()) / -Expm1(-I(u.lo()))), y(I(u.hi()) / -Expm1(-I(u.hi())));
  const I a = k == 4   ? I(1) + q * (I(4) + q)
              : k == 5 ? I(1) + q * (I(11) + q * (I(11) + q))
                       : I(1) + q * (I(26) + q * (I(66) + q * (I(26) + q)));
  return pw(hull(x, y), k) * q * a;
}
static long cover(R a, R b, const std::function<bool(I)>& good, int depth = 0) {
  if (good(I(a, b))) return 1;
  need(depth < 40, "kernel majorant");
  const R c = (a + b) / 2;
  return cover(a, c, good, depth + 1) + cover(c, b, good, depth + 1);
}
int main() {
  ivl_init();
  // For 0<u<=1/2 see the text.
  long n = cover(.5, 2.25, [](I u) { return f(4, u).hi() < dec_const(60434, 10000).lo(); });
  n += cover(.5, 3.9, [](I u) { return f(5, u).hi() < dec_const(24846, 1000).lo(); });
  n += cover(2.19, 4, [](I u) { return (f(5, u) - I(4) * f(4, u)).lo() > 0; });
  n += cover(3.79, 5, [](I u) { return (f(6, u) - I(5) * f(5, u)).lo() > 0; });
  printf("kernel majorants verified on %ld intervals\n", n);
}
