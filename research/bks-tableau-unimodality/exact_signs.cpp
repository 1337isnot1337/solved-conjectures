// Exact signs of f_k-f_{k-1}, 1<=k<=D/2, for lambda=(L,nu), L>=nu_1, L>=number of rows of lambda.
// (1-q)F = prod_i (1-q^{a_i}) * (1-q)/prod_{h in nu}(1-q^h),  a_i=L+i-nu_i (i=1..m, zero padding).
// Arithmetic modulo 2^(64W); the true values are below f^lambda < 2^(64W-1), so the top bit is the sign.
// exact all n0 n1 | exact aft m0 m1 n0 n1 | exact thin n0 n1      [part parts]  prints every shape with a
// negative difference and a summary. Prefix the first word with f (fall, faft, fthin) to try the certified
// floating filter first.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <functional>
#include <limits>
#include <x86intrin.h>
#include <omp.h>
using namespace std;
typedef unsigned long long U;
typedef vector<int> P;
#ifndef W
#define W 4
#endif
struct Z {
  U a[W];
};
static inline void add(Z& x, const Z& y) {
  unsigned char c = 0;
  for (int i = 0; i < W; i++) c = _addcarry_u64(c, x.a[i], y.a[i], &x.a[i]);
}
static inline void sub(Z& x, const Z& y) {
  unsigned char c = 0;
  for (int i = 0; i < W; i++) c = _subborrow_u64(c, x.a[i], y.a[i], &x.a[i]);
}
struct Out {
  long shapes = 0, cert = 0, cert2 = 0, neg = 0;
  vector<pair<int, string>> ex;
};
static void run(const P& nu, int n0, int n1, vector<Z>& S, vector<Z>& c, Out& o) {
  int m = 0;
  for (int x : nu) m += x;
  int l = nu.size(), l0 = max(l + 1, m ? nu[0] : 1);
  n0 = max(n0, m + l0);
  if (n0 > n1) return;
  vector<int> h;
  for (int i = 0; i < l; i++)
    for (int j = 0; j < nu[i]; j++) {
      int b = 0;
      while (i + b < l && nu[i + b] > j) b++;
      h.push_back(nu[i] - j + b - 1);
    }
  long sh = 0;
  for (int x : h) sh += x;
  auto deg = [&](int L) {
    long s = 0;
    for (int i = 1; i <= m; i++) s += L + i - (i <= l ? nu[i - 1] : 0);
    return s - sh;
  };
  int K = max(0L, deg(n1 - m) / 2);
  if ((int)S.size() < K + 1) S.resize(K + 1), c.resize(K + 1);
  memset(S.data(), 0, (K + 1) * sizeof(Z));
  S[0].a[0] = 1;
  bool one = false;
  for (int x : h) {
    if (x == 1 && !one) {
      one = true;
      continue;
    }
    for (int k = x; k <= K; k++) add(S[k], S[k - x]);
  }
  if (!one)
    for (int k = K; k >= 1; k--) sub(S[k], S[k - 1]);
  for (int n = n0; n <= n1; n++) {
    int L = n - m;
    int D = deg(L), H = D / 2;
    memcpy(c.data(), S.data(), (H + 1) * sizeof(Z));
    for (int i = m; i >= 1; i--) {
      int a = L + i - (i <= l ? nu[i - 1] : 0);
      for (int k = H; k >= a; k--) sub(c[k], c[k - a]);
    }
    o.shapes++;
    string ks;
    int cnt = 0;
    for (int k = 1; k <= H; k++)
      if (c[k].a[W - 1] >> 63) {
        if (cnt++ < 4) ks += " " + to_string(k);
      }
    if (cnt) {
      o.neg++;
      string s = "n=" + to_string(n) + " (" + to_string(L);
      for (int x : nu) s += "," + to_string(x);
      s += ") D=" + to_string(D) + " neg=" + to_string(cnt) + " k=" + ks;
      o.ex.push_back({n, s});
    }
  }
}

// Certified filter in floating type T (unit roundoff at most ulp). After cancelling equal factors, numerators
// (1-q^a) are applied in ascending and denominators (1-q^h) in descending order, alternately. c is the
// computed coefficient and e a running bound for |c-true|:
//   |fl(x+-y)-(x'+-y')| <= e_x+e_y+ulp|fl(x+-y)|.   Rounding inside e itself changes it by a relative amount
//   far below 1/1000.
template <class T>
static bool certified(const P& nu, int L, vector<T>& Cv, vector<T>& Ev, T ulp) {
  int m = 0;
  for (int x : nu) m += x;
  int l = nu.size(), n = L + m;
  vector<int> cnt(n + 2, 0);
  long D = 0;
  for (int i = 1; i <= m; i++) {
    int a = L + i - (i <= l ? nu[i - 1] : 0);
    cnt[a]++;
    D += a;
  }
  for (int i = 0; i < l; i++) {
    int b = l - 1;
    for (int j = 0; j < nu[i]; j++) {
      while (nu[b] <= j) b--;
      int h = nu[i] - j + b - i;
      cnt[h]--;
      D -= h;
    }
  }
  cnt[1]++;
  const int K = D / 2;
  if (K < 1) return true;
  if ((int)Cv.size() < K + 1) Cv.resize(K + 1), Ev.resize(K + 1);
  T *c = Cv.data(), *e = Ev.data();
  fill(c, c + K + 1, T(0));
  fill(e, e + K + 1, T(0));
  c[0] = 1;
  int A = 1, H = n;
  auto na = [&]() {
    while (A <= n && cnt[A] <= 0) A++;
    return A <= n;
  };
  auto nh = [&]() {
    while (H >= 1 && cnt[H] >= 0) H--;
    return H >= 1;
  };
  while (true) {
    bool x = na(), y = nh();
    if (!x && !y) break;
    if (x) {
      int a = A;
      cnt[A]--;
      for (int hi = K; hi >= a; hi -= a) {
        int lo = max(a, hi - a + 1), t = hi - lo + 1;
        T *p = c + lo, *q = c + lo - a, *r = e + lo, *s = e + lo - a;
#pragma GCC ivdep
        for (int j = 0; j < t; j++) {
          p[j] -= q[j];
          r[j] += s[j] + ulp * (p[j] < 0 ? -p[j] : p[j]);
        }
      }
    }
    if (y) {
      int h = H;
      cnt[H]++;
      if (h >= 8)
        for (int k = h; k <= K; k += h) {
          int t = min(h, K - k + 1);
          T *p = c + k, *q = c + k - h, *r = e + k, *s = e + k - h;
#pragma GCC ivdep
          for (int j = 0; j < t; j++) {
            p[j] += q[j];
            r[j] += s[j] + ulp * (p[j] < 0 ? -p[j] : p[j]);
          }
        }
      else
        for (int k = h; k <= K; k++) {
          c[k] += c[k - h];
          e[k] += e[k - h] + ulp * (c[k] < 0 ? -c[k] : c[k]);
        }
    }
  }
  for (int k = 1; k <= K; k++)
    if (!(c[k] > T(1.001) * e[k] || (c[k] == 0 && e[k] == 0))) return false;
  return true;
}
int main(int ac, char** av) {
  if (ac < 4 || numeric_limits<long double>::digits != 64) return 2;
  string md = av[1];
  bool fast = md[0] == 'f';
  if (fast) md = md.substr(1);
  vector<P> V;
  int n0, n1, q;
  auto parts = [&](int m, int mx, auto&& f) {
    P p;
    function<void(int, int)> g = [&](int r, int x) {
      if (!r) {
        f(p);
        return;
      }
      for (int y = min(r, x); y >= 1; y--) {
        p.push_back(y);
        g(r - y, y);
        p.pop_back();
      }
    };
    g(m, mx);
  };
  int part = 0, np = 1;
  if (md == "all") {
    n0 = atoi(av[2]);
    n1 = atoi(av[3]);
    q = 4;
  } else if (md == "aft") {
    n0 = atoi(av[4]);
    n1 = atoi(av[5]);
    q = 6;
  } else {
    n0 = atoi(av[2]);
    n1 = atoi(av[3]);
    q = 4;
  }
  if (ac > q + 1) part = atoi(av[q]), np = atoi(av[q + 1]);
  long id = 0;
  auto keep = [&](const P& p) {
    if (id++ % np == part) V.push_back(p);
  };
  if (md == "all") {
    for (int m = 0; m < n1; m++)
      parts(m, m, [&](const P& p) {
        int l = p.size();
        if (m + max(l + 1, m ? p[0] : 1) <= n1) keep(p);
      });
  } else if (md == "aft") {
    for (int m = atoi(av[2]); m <= atoi(av[3]); m++) parts(m, m, keep);
  } else
    for (int M = 1; 2 * M <= n1; M++)
      for (int r = 0; r <= 4; r++)
        parts(r, min(r, M), [&](const P& p) {
          if (M + r < 27) return;
          P x{M};
          for (int y : p) x.push_back(y);
          keep(x);
        });
  vector<Out> O(omp_get_max_threads());
#pragma omp parallel
  {
    vector<Z> S, c;
    vector<double> A, B;
    vector<long double> A2, B2;
    Out& o = O[omp_get_thread_num()];
#pragma omp for schedule(dynamic, 16)
    for (size_t i = 0; i < V.size(); i++) {
      if (!fast) {
        run(V[i], n0, n1, S, c, o);
        continue;
      }
      const P& nu = V[i];
      int m = 0;
      for (int x : nu) m += x;
      for (int n = max(n0, m + max((int)nu.size() + 1, m ? nu[0] : 1)); n <= n1; n++) {
        if (certified<double>(nu, n - m, A, B, 0x1p-52)) {
          o.shapes++;
          o.cert++;
        } else if (certified<long double>(nu, n - m, A2, B2, 0x1p-63L)) {
          o.shapes++;
          o.cert2++;
        } else run(nu, n, n, S, c, o);
      }
    }
  }
  Out T;
  for (auto& o : O) {
    T.shapes += o.shapes;
    T.neg += o.neg;
    T.cert += o.cert;
    T.cert2 += o.cert2;
    for (auto& e : o.ex) T.ex.push_back(e);
  }
  sort(T.ex.begin(), T.ex.end());
  for (auto& e : T.ex) puts(e.second.c_str());
  printf("%s", md.c_str());
  for (int i = 2; i < ac; i++) printf(" %s", av[i]);
  printf(": nu=%zu shapes=%ld certified: double=%ld long_double=%ld with_negative=%ld\n", V.size(), T.shapes,
         T.cert, T.cert2, T.neg);
}
