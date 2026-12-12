// Exact polynomial bounds for the signed length profiles.
// g++ -std=c++20 -O3 moments.cpp -lgmpxx -lgmp -o moments
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <cassert>
#include <climits>
#include <ctime>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using namespace std;
static_assert(sizeof(long) * CHAR_BIT >= 64);
using Z = mpz_class;
using ZZ = vector<Z>;
const int R = 78, D = R + R / 3, Q = 3 * R / 2;
Z fact[2 * D + 1], binom_[Q + 1][Q + 1];
ZZ U[2 * D + 1];
const int A = 48, H = R + A;
int idx[D + 1][D + 1][H + 1], cells = 0;
int last_d(int p) { return (p < A ? max(H - 1, D) : D) - p; }
vector<ZZ> grid;
// U[n] gives the unnormalized derivatives of the centered, 30-scaled
// discrete uniform factor for a transposition. Odd powers vanish.
void setup() {
  fact[0] = 1;
  for (int t = 1; t <= 2 * D; t++)
    fact[t] = fact[t - 1] * t;
  for (int t = 0; t <= Q; t++) {
    binom_[t][0] = 1;
    for (int j = 1; j <= t; j++)
      binom_[t][j] = binom_[t - 1][j] + binom_[t - 1][j - 1];
  }
  for (int n = 2; n <= 2 * D; n++) {
    U[n].resize(R + 1);
    for (int j = 1; j < 2 * n - 2; j += 2) {
      Z x = 2;
      long base = 15 * j;
      for (int i = 0; i <= R; i += 2) {
        U[n][i] += x;
        x *= base * base;
      }
    }
  }
  for (int m = 0; m <= D; m++)
    for (int b = 0; b <= D - m; b++)
      for (int d = 0; d <= last_d(m + b); d++)
        idx[m][b][d] = cells++;
  grid.resize(cells);
}
// W = 900 times the variance.
long v(int m, int a, int b) {
  long n = 2 * m + a + b;
  return 5 * (m * (40 * n * n - 48 * n * m + 16L * m * m + 8 * (a + b) - 35) +
              a * b * (15 * n - 10 * m + 15));
}
void convolve(ZZ &z, const ZZ &g, const ZZ &h, int step = 1, bool rev = false) {
  Z tmp;
  for (int j = 0; j <= R; j += step) {
    if (h[j] == 0)
      continue;
    for (int i = j; i <= R; i++) {
      tmp = binom_[i][j] * h[j];
      if (rev && (i - j) % 2)
        mpz_submul(z[i].get_mpz_t(), tmp.get_mpz_t(), g[i - j].get_mpz_t());
      else
        mpz_addmul(z[i].get_mpz_t(), tmp.get_mpz_t(), g[i - j].get_mpz_t());
    }
  }
}
// At (m,b,d) store r! 30^r B_r multiplied by the size of the class.
// Reversed children at d=0 require the sign (-1)^r.
void row(int m, int b, int d) {
  int a = b + d, n = 2 * m + a + b;
  assert(n <= 2 * D);
  ZZ &z = grid[idx[m][b][d]];
  z.resize(R + 1);
  auto br = [&](int m0, int a0, int b0, int delta) {
    long scale = v(m0, a0, b0) - v(m, a, b);
    ZZ h(R + 1);
    h[0] = 1;
    h[1] = delta;
    for (int k = 2; k <= R; k++)
      h[k] = delta * h[k - 1] + (k - 1) * scale * h[k - 2];
    if (m0 < m) {
      ZZ g(R + 1);
      convolve(g, h, U[n], 2);
      h.swap(g);
    }
    int b1 = min(a0, b0), d1 = abs(a0 - b0);
    assert(d1 <= last_d(m0 + b1));
    const ZZ &child = grid.at(idx[m0][b1][d1]);
    assert(child.size() == R + 1);
    convolve(z, child, h, 1, a0 < b0);
  };
  if (!n)
    z[0] = 1;
  if (a)
    br(m, a - 1, b, -20 * m - 15 * b);
  if (b)
    br(m, a, b - 1, 20 * m + 15 * a);
  if (m)
    br(m - 1, a, b, 10 * d);
  assert(z[0] * fact[m] * fact[a] * fact[b] == fact[n]);
  assert(z[1] == 0 && z[2] == 0);
  assert(z[3] * 11340 == z[0] * m * d *
                             (112 * n * n - 112 * n * m + 32 * m * m -
                              7 * a * b + 168 * n - 96 * m + 8) *
                             6 * 27000);
}
void full() {
  for (int m = 0; m <= D; m++)
    for (int b = 0; b <= D - m; b++)
      for (int d = 0; d <= last_d(m + b); d++)
        row(m, b, d);
}
// On the simplex of degree lim, take divided differences along each
// coordinate. After all three passes, convert each falling factorial
// basis to ordinary powers, by descending Horner multiplication.
void transform(vector<Z> &f, int lim) {
  Z *g[D + 1];
  for (int rep = 0; rep < 2; rep++)
    for (int r = 0; r < 3; r++)
      for (int i = 0; i <= lim; i++)
        for (int j = 0; j <= lim - i; j++) {
          int t = lim - i - j;
          for (int l = 0; l <= t; l++)
            g[l] = &f[r == 0   ? idx[l][i][j]
                      : r == 1 ? idx[i][l][j]
                               : idx[i][j][l]];
          if (rep == 0) {
            for (int l = 1; l <= t; l++)
              for (int k = t; k >= l; k--) {
                auto dst = g[k]->get_mpz_t();
                mpz_sub(dst, dst, g[k - 1]->get_mpz_t());
                if (l > 1) {
                  assert(mpz_divisible_ui_p(dst, l));
                  mpz_divexact_ui(dst, dst, l);
                }
              }
          } else {
            for (int l = t - 1; l >= 1; l--)
              for (int k = l; k < t; k++)
                mpz_submul_ui(g[k]->get_mpz_t(), g[k + 1]->get_mpz_t(), l);
          }
        }
}

const int PREC = 24, LOW = 8;
Z unit, best[A + 1][R + 1];
// Store the maximum ratio rounded UP in units of 10^-24 after
// multiplication by 4^l. No floating-point arithmetic enters a bound.
void record(int p, int l, const Z &num, const Z &den) {
  assert(den > 0);
  Z u = (abs(num) * unit) << (2 * l);
  if (u > best[p][l] * den)
    mpz_cdiv_q(best[p][l].get_mpz_t(), u.get_mpz_t(), den.get_mpz_t());
}
Z root(const Z &n) {
  Z z;
  mpz_sqrt(z.get_mpz_t(), n.get_mpz_t());
  return z;
}
// Fixed p<48. Compare coefficients of univariate polynomials in d.
void fixed(int m, int b) {
  const int p = m + b;
  long v0 = v(m, b, b), v2 = 75 * b + 200 * m, v1 = v(m, b + 1, b) - v0 - v2;
  assert(v0 > 0 && v1 > 0 && v2 > 0 && v(m, b + 2, b) == v0 + 2 * v1 + 4 * v2);
  const long scale = 4096;
  const Z sq = Z(scale) * scale;
  Z x0 = root(sq * v0), x1 = root(sq * v2);
  if (2 * x0 * x1 > v1 * sq)
    x0 = (v1 * sq) / (2 * x1);
  assert(x0 * x0 <= v0 * sq && x1 * x1 <= v2 * sq && 2 * x0 * x1 <= v1 * sq);
  ZZ w(R + 1), h(R + 1);
  w[0] = 1;
  for (int l = 2; l <= R; l++) {
    if (l % 2 == 0)
      for (int d = l; d >= 0; d--) {
        w[d] *= v0;
        if (d)
          w[d] += w[d - 1] * v1;
        if (d >= 2)
          w[d] += w[d - 2] * v2;
      }
    if (l == 2)
      continue;
    // Interpolate from d=0,...,l. The extra l! clears divided differences.
    for (int d = 0; d <= l; d++) {
      auto &G = grid[idx[m][b][d]];
      h[d] = G[l] * fact[l] * G[0];
    }
    for (int j = 1; j <= l; j++)
      for (int k = l; k >= j; k--) {
        h[k] -= h[k - 1];
        assert(h[k] % j == 0);
        h[k] /= j;
      }
    for (int j = l - 1; j >= 1; j--)
      for (int k = j; k < l; k++)
        h[k] -= h[k + 1] * j;
    Z fac = fact[2 * D] * fact[l] * fact[l];
    for (int d = 0; d <= l; d++) {
      if (l % 2) {
        Z u = w[d] * x0;
        if (d)
          u += w[d - 1] * x1;
        record(p, l, h[d] * scale, fac * u);
      } else
        record(p, l, h[d], fac * w[d]);
    }
  }
}
// Matrices indexed by the m and d exponents, b exponent implicit.
Z num[Q + 1][Q + 1], den[Q + 1][Q + 1], tmp[Q + 1][Q + 1];
void mul(int i, int k, long c) {
  for (int t = 0; t + i <= Q; t++)
    for (int h = 0; h + k + t + i <= Q; h++)
      tmp[t + i][h + k] += c * den[t][h];
}
void stepden(int r) {
  for (int t = 0; t <= Q; t++)
    for (int h = 0; h <= Q; h++)
      tmp[t][h] = 0;
  if (r % 2 == 1) {
    mul(1, 0, 138);
    mul(0, 0, 84);
    mul(0, 1, 60);
  } else {
    mul(3, 0, 400);
    mul(2, 0, 1120);
    mul(1, 0, 900);
    mul(0, 0, 150);
    mul(2, 1, 560);
    mul(1, 1, 900);
    mul(0, 1, 225);
    mul(1, 2, 200);
    mul(0, 2, 75);
    for (int t = 0; t <= Q; t++)
      for (int h = 0; h <= Q; h++)
        den[t][h] = tmp[t][h];
  }
}
Z power(long x, int y) {
  Z z;
  mpz_ui_pow_ui(z.get_mpz_t(), x, y);
  return z;
}
// Check a value of the reconstructed polynomial before taking absolute values.
void cross(const ZZ &f, int r, int L, int m, int b, int d) {
  assert(m + b <= D && d <= last_d(m + b));
  Z x = 0;
  for (int i = L; i >= 0; i--) {
    Z y = 0;
    for (int j = L - i; j >= 0; j--) {
      Z z = 0;
      for (int k = L - i - j; k >= 0; k--) {
        z *= d;
        z += f[idx[i][j][k]];
      }
      y *= b;
      y += z;
    }
    x *= m;
    x += y;
  }
  auto &g = grid[idx[m][b][d]];
  assert(x == g[r] * g[0] * fact[L]);
}
// p>=48. Homogenize every monomial to degree T using (m+b)/48.
// The denominator matrix represents powers of the cubic part of W,
// with the extra factor 138m+84b+60d in odd degrees.
void bound(int r) {
  int L = r + r / 3, T = 3 * r / 2;
  ZZ f(cells);
  for (int m = 0; m <= L; m++)
    for (int b = 0; b <= L - m; b++)
      for (int d = 0; d <= L - m - b; d++) {
        int j = idx[m][b][d];
        f[j] = grid[j][r] * grid[j][0] * fact[L];
      }
  transform(f, L);
  cross(f, r, L, 17, 30, 78);
  cross(f, r, L, 10, 50, 38);
  for (auto &g : grid)
    Z().swap(g[r]);
  for (int i = 0; i <= T; i++)
    for (int h = 0; h <= T - i; h++)
      num[i][h] = 0;
  ZZ powA(T + 1);
  powA[0] = 1;
  for (int k = 1; k <= T; k++)
    powA[k] = powA[k - 1] * A;
  for (int m = 0; m <= L; m++)
    for (int b = 0; b <= L - m; b++)
      for (int d = 0; d <= L - m - b; d++) {
        Z &z = f[idx[m][b][d]];
        if (!z)
          continue;
        assert(d <= r);
        int u = T - m - b - d;
        Z c = abs(z) * powA[T - u];
        for (int k = 0; k <= u; k++)
          num[m + k][d] += c * binom_[u][k];
      }
  const long J = 80 * A * A;
  const int e = (r + 1) / 2;
  Z fac = fact[2 * D] * fact[L] * fact[r] * powA[T] * power(J - 35, e);
  Z scale = power(J, e);
  for (int i = 0; i <= T; i++)
    for (int k = 0; k + i <= T; k++)
      if (num[i][k])
        record(A, r, num[i][k] * scale, fac * tmp[i][k]);
}
int main() {
  unit = power(10, PREC);
  // 48 times the cubic is coefficientwise at least
  // (m+b)(138m+84b+60d)^2, a lower bound for odd powers.
  static_assert(A == 48);
  const long M = 138, B = 84, U0 = 60;
  assert(A * 400 >= M * M && A * 1120 >= M * M + 2 * M * B &&
         A * 900 >= B * B + 2 * M * B && A * 150 >= B * B);
  assert(A * 560 >= 2 * M * U0 && A * 900 >= 2 * (M + B) * U0 &&
         A * 225 >= 2 * B * U0);
  assert(A * 200 >= U0 * U0 && A * 75 >= U0 * U0);
  setup();
  full();
  cerr << "grid " << cells << " " << double(clock()) / CLOCKS_PER_SEC << endl;
  // Replace the class size with its complement in (2D)!.
  for (auto &g : grid) {
    assert(fact[2 * D] % g[0] == 0);
    g[0] = fact[2 * D] / g[0];
  }
  for (int p = LOW; p < A; p++) {
    for (int m = 0; m <= p; m++)
      fixed(m, p - m);
    for (int r = 3; r <= R; r++)
      cout << p << " " << r << " " << best[p][r] << "\n";
    cout.flush();
  }
  cerr << "fixed " << double(clock()) / CLOCKS_PER_SEC << endl;
  den[0][0] = 1;
  for (int r = 2; r <= R; r++) {
    stepden(r);
    if (r > 2) {
      bound(r);
      cout << A << " " << r << " " << best[A][r] << endl;
    }
  }
  cerr << "end " << double(clock()) / CLOCKS_PER_SEC << endl;
}
