// Signed length profiles. Interval primitives adapted from the q-Bessel
// verifier. See FREQUENCIES.md. Use C++20, -ffp-contract=off -fno-fast-math.
#if defined(__FAST_MATH__) || defined(NDEBUG)
#error "Build with strict arithmetic and assertions enabled"
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
using namespace std;

// One representable value outwards after every rounded operation. The stated
// decimal constants except the enclosing pi bounds are widened by C or by an
// explicit up/dn.
static_assert(numeric_limits<double>::is_iec559 && sizeof(double) == 8);
static_assert(FLT_EVAL_METHOD == 0);
static_assert(bit_cast<uint64_t>(1.0) == 0x3ff0000000000000ULL);

inline double up(double t) {
  if (!isfinite(t))
    abort();
  if (t == 0)
    return numeric_limits<double>::denorm_min();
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
  if (!(b.l > 0))
    abort();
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

long long cells = 0, bins = 0;
int maxdepth = 0;
double worst = 0;
const double lim = dn(.078);
const I pi{3.14159, 3.14160};

double pospow(double x, int n) {
  assert(x >= 0 && n >= 0);
  double p = 1;
  while (n) {
    if (n & 1)
      p = up(p * x);
    n >>= 1;
    if (n)
      x = up(x * x);
  }
  return p;
}
// e^-a <= (1+a/4096)^-4096 for a >= 0.
double decay_bound(I a) {
  return pospow((1 / (1 + I(max(0., a.l)) / 4096)).h, 4096);
}
// Bound the magnitude of the average of the singleton phases for
// x = n theta, y = 1/n. Monotonicity of sinc gives the inner bound.
double c_bound(I x, I y, int m) {
  I s = 1 - (2 * m) * y;
  assert(s.l > 0);
  double high;
  if (x.h <= 6.25) {
    I h = sq(I(max(0., (s * x / 2).l)));
    // sin(t)/t through positive power 12.
    I z(1);
    for (int j = 6; j > 0; j--)
      z = 1 - z * h / ((2 * j) * (2 * j + 1));
    high = (z / (1 - sq(x * y) / 24)).h;
  } else {
    double scale = pi.h;
    if ((x * y).h < 4)
      scale = min(scale, (2 / (1 - sq(x * y) / 24)).h);
    high = ((2 * m * y + I(scale) / x) / s).h;
  }
  return clamp(high, 0., 1.);
}
// The integrated Cauchy estimate. The upper bound w on the optimal
// root and the lower endpoint of a = b/(n-2m) enlarge the base.
double sign_bound(I x, I y, int m, int b) {
  if (!b)
    return 1;
  const double c = c_bound(x, y, m);
  if (c >= 1)
    return 1;
  I a = b * y / (1 - 2 * m * y);
  a.cap({0, .5});
  assert(!a.bad());
  I z(a.h);
  I g = 1 - z;
  I u = (1 - 2 * z) * c;
  double w = min(1., ((u + root(sq(u) + 4 * g * z)) / (2 * g)).h);
  assert(w > 0);
  I L(max(0., (1 - I(c) / w).l));
  I t = a.l * L;
  I E = L * (.5 + t * (.25 + t * (I(1) / 6 + t / 8)));
  double r = up(w * decay_bound(E));
  I K = b >= 10 ? C(2.56) : I(3);
  double f = (K * root(b * (1 - a))).h;
  if (c > 0)
    f = min(f, (K * C(.627) * root(I(w) / c)).h);
  return min(1., up(f * pospow(r, b)));
}
// Bound J_2 on a reciprocal-rank interval. A return value of 1 asks
// the caller to split instead of accepting an inconclusive interval.
double bound(int m, int b, I h, int depth) {
  int p = m + b;
  I v = (m * (40 - 48 * m * h + 16 * sq(m * h) + 8 * h * (1 - 2 * m * h) -
              35 * sq(h)) +
         b * (1 - (2 * m + b) * h) * (15 - 10 * m * h + 15 * h)) /
        180;
  v.cap({(I(p) / 24).l, I(p / 4.).h});
  assert(!v.bad());
  I R = root(v);
  I T = C(2.9);
  double start = (4 / R).l;
  double answer = start < T.h ? up(.044) : 0;
  if (answer > 0)
    answer = min(answer, max(0., (2.25 / pi * decay_bound(C(4.8)) *
                                  (sq(T) * T * v * R - 64) / 3)
                                     .h));
  I weight = v * R / pi;
  int stop = m >= 6 ? 512 : 2048 * p;
  double end = h.l == 0 ? stop : min(double(stop), (pi / h.l).h);
  I clip = m * (1 - 2 * h) * (6 - 2 * m * h) / 90 * sq(T);
  double low = decay_bound(clip);
  I cost(0);
  // Rounded internal mesh points are shared by both adjacent bins.
  double left = max(start, T.l);
  double ratio = ldexp(.125, -min(7, depth));
  while (left < end) {
    ++bins;
    double right = min(end, left * (1 + (left < 6.25 ? ratio : 2 * ratio)));
    if (left < 6.25)
      right = min(6.25, right);
    assert(right > left);
    I x(left, right), y = h;
    y.h = min(h.h, (pi / left).h);
    if (y.bad())
      break;
    double bound = low;
    if (m) {
      double scale = pi.h;
      if ((x * y).h < 4)
        scale = min(scale, (2 / (1 - sq(x * y) / 24)).h);
      double gain = (I(scale) / (x * root(1 - (m - 1) * y))).h;
      if (gain < 1)
        bound = min(bound, pospow(gain, m));
    }
    double cf = min(1., up(bound * sign_bound(x, y, m, b)));
    cost = cost + ((I(right) * right * right - I(left) * left * left) / 3) * cf;
    if ((cost * weight + answer).h >= lim)
      return 1;
    left = right;
  }
  if (m >= 6)
    cost =
        cost + I(stop) * stop * stop * pospow((C(4.45) / stop).h, m) / (m - 3);
  else
    answer = up(answer + up(.00004));
  return (cost * weight + answer).h;
}
void check(int m, int b, I h, int depth = 0) {
  double c = bound(m, b, h, depth);
  if (c < lim) {
    ++cells;
    maxdepth = max(maxdepth, depth);
    worst = max(worst, c);
    return;
  }
  if (depth >= 9) {
    fprintf(stderr, "failed %d %d at [%.15g,%.15g] depth %d error %.12g\n", m,
            b, h.l, h.h, depth, c);
    abort();
  }
  double mid = h.mid();
  check(m, b, {h.l, mid}, depth + 1);
  check(m, b, {mid, h.h}, depth + 1);
}

// Continuous parameters for the branch signs. h=1/p, t=p/n, alpha=m/p.
I Vnorm(I M, I A, I B, I Y, I r, I t) {
  I u = M * t;
  return (M * (40 * sq(Y) - 48 * Y * u + 16 * sq(u) + 8 * r * (Y - 2 * u) -
               35 * sq(r)) +
          B * A * (15 * Y - 10 * u + 15 * r)) /
         180;
}
double g_lower(double x, I z) {
  if (x <= 0)
    return 0;
  // Lower bound e^{-u} by (1-u/1024)^1024.
  I a = 1 - (sq(x) + sq(z)) / 2048;
  if (a.l <= 0)
    return 0;
  for (int i = 0; i < 10; i++)
    a = sq(a);
  return (x * a / root(2 * pi)).l;
}
long long branches = 0, accepted = 0;
int branchDepth = 0;
void slopes(I alpha, I t, I h, int depth = 0) {
  ++branches;
  h.cap({0, min(alpha.h, up(1 - alpha.l))});
  if (h.bad())
    return;
  alpha.cap({h.l, up(1 - h.l)});
  if (alpha.bad())
    return;
  I r = (h * t);
  r.cap({0, (I(1) / 112).h});
  if (r.bad())
    return;
  I a = nonneg(1 - (1 + alpha) * t);
  I b = nonneg(1 - alpha);
  I v = Vnorm(alpha, a, b, 1, r, t);
  v.cap({(I(1) / 24).l, .25});
  assert(!v.bad());
  bool ok = true;
  for (int i = 0; i < 3; i++) {
    I M = i == 2 ? nonneg(alpha - h) : alpha;
    I A = i == 0 ? nonneg(a - r) : a;
    I B = i == 1 ? nonneg(b - h) : b;
    I Y = 1 - (i == 2 ? 2 : 1) * r;
    I vc = Vnorm(M, A, B, Y, r, t);
    if (vc.l <= 0) {
      ok = false;
      break;
    }
    I delta = i == 0   ? (2 * alpha / 3 + b / 2) * t
              : i == 1 ? 2 * alpha * t / 3 + a / 2
                       : (1 - 2 * t) / 3;
    I offs = root(h) * (delta + r / 2);
    I w = (I(16) / 25) * root(v);
    I y = (w + I(-offs.h, offs.h)) / root(vc);
    I z = (i == 2 ? 1 - r : r / 2) * root(h) / root(vc);
    if (min(g_lower(y.l, z), g_lower(y.h, z)) <= up(.067)) {
      ok = false;
      break;
    }
  }
  if (ok) {
    ++accepted;
    branchDepth = max(branchDepth, depth);
    return;
  }
  if (depth > 45) {
    fprintf(stderr, "slope failure\n");
    abort();
  }
  I intervals[3] = {alpha, t, h};
  int k = 0;
  if (t.len() * 2 > alpha.len())
    k = 1;
  if (h.len() * 12 > max(alpha.len(), 2 * t.len()))
    k = 2;
  I z = intervals[k];
  intervals[k].h = z.mid();
  slopes(intervals[0], intervals[1], intervals[2], depth + 1);
  intervals[k] = {z.mid(), z.h};
  slopes(intervals[0], intervals[1], intervals[2], depth + 1);
}
int main() {
  assert(fegetround() == FE_TONEAREST);
  slopes({0, 1}, {0, .5}, {0, (I(1) / 15).h});
  printf("slopes %lld cells, %lld accepted, depth %d\n", branches, accepted,
         branchDepth);
  int rows = 0;
  for (int p = 14; p <= 299; p++) {
    for (int m = 0; m <= p; m++) {
      check(m, p - m, {0, (I(1) / max(110, 2 * p)).h});
      rows++;
    }
    if (p % 10 == 0 || p < 20) {
      printf("p <= %i: %i rows, %lld cells, %lld bins, depth %i, largest bound "
             "%.9g\n",
             p, rows, cells, bins, maxdepth, worst);
      fflush(stdout);
    }
  }
  printf("%i rows, %lld cells, %lld bins, depth %i, largest bound %.9g\n", rows,
         cells, bins, maxdepth, worst);
}
