// Rigorous lower bound for  sum_{v=1}^V (p_v-p_{v+1}) N(v)  over real N>=0 with
//   l_v <= N(v) <= u_v,   N(v) <= N(v+1) <= g_v N(v).
// Working from v=V down to 1 we keep a function that bounds the remaining minimum from below,
//   Phi(N) = m + sum_A w (x-N)^+ + sum_B w (N-x)^+ - c N,      w,c>=0,  N=N(v).
// Each step uses only
//   w(x-N)^+ + dN = dx + (w-d)(x-N)^+ + d(N-x)^+      (0<=d<=w)          [add a positive multiple of N]
//   w(N-x)^+ - dN = -dx + (w-d)(N-x)^+ + d(x-N)^+     (0<=d<=w)          [add a negative multiple of N]
//   aN >= a f + a(N-f)^+ for N>=f,   -bN = -bC + b(C-N)^+ for N<=C,
//   min over N<=N'<=gN of each term: (x-N')^+ >= g (x/g-N)^+,  (N'-x)^+ >= (N-x)^+,  -cN' >= -cgN.
// These hold for every choice of entries, so the order of the stacks matters for quality only.
// All arithmetic is done rounding down; every quantity enters so that lowering it lowers Phi. The result is a
// true lower bound.
#pragma once
#include <vector>
#include <cfenv>
#include <cmath>
#include <algorithm>
typedef double R;
typedef std::vector<R> D;
struct LP {
  int V;
  D l, u, g;
  std::vector<std::pair<R, R>> A, B; /* A: position=first*sp, weight=second*sw */
  void init(int V_) {
    V = V_;
    l.assign(V + 2, 0);
    u = l;
    g = l;
  }
  R bound(const D& p) {
    const int old = fegetround();
    fesetround(FE_DOWNWARD);
    const R r = down(p);
    fesetround(old);
    return r;
  }
  // Runs in downward rounding mode. Kept out of line so that no operation moves across the mode change.
  __attribute__((noinline)) R down(const D& p) {
    A.clear();
    B.clear();
    R m = 0, sp = 1, sw = 1, fl = l[V], ce = u[V], nc = 0; /* nc=-c<=0 */
    const R INF = 1e290;
    for (int v = V; v >= 1; v--) {
      if (v < V) {
        R G = g[v];
        sp = sp / G;
        sw = sw * (-((-1.0) * G)); /* sw rounded down */
        nc = nc * G;
        fl = std::max(l[v], fl / G);
        ce = std::min(ce, u[v]);
        R q = 0;
        while (!B.empty() && B.back().first < fl) {
          m = m + B.back().second * (fl - B.back().first);
          q = q + B.back().second;
          B.pop_back();
        }
        if (q > 0) B.push_back({fl, q});
        q = 0;
        while (!A.empty() && A.back().first * sp > ce) {
          R w = A.back().second * sw;
          m = m + w * (A.back().first * sp - ce);
          q = q + w;
          A.pop_back();
        }
        if (q > 0) A.push_back({ce / sp, q / sw});
      }
      R a = (p[v] - p[v + 1]) + nc;
      nc = 0;
      while (a > 0) {
        if (A.empty()) {
          m = m + a * fl;
          B.push_back({fl, a});
          break;
        }
        R x = A.back().first * sp, w = A.back().second * sw;
        if (x <= fl) {
          A.clear();
          continue;
        }
        if (w > a) {
          A.back().second = (w - a) / sw;
          m = m + a * x;
          B.push_back({x, a});
          break;
        }
        m = m + w * x;
        B.push_back({x, w});
        A.pop_back();
        a = a - w;
      }
      while (a < 0) {
        if (B.empty() || B.back().first >= ce) {
          B.clear();
          if (ce >= INF) {
            nc = a;
            break;
          }
          m = m + a * ce;
          A.push_back({ce / sp, (-a) / sw});
          break;
        }
        auto& T = B.back();
        R x = T.first, w = T.second;
        if (w + a > 0) {
          T.second = w + a;
          m = m + a * x;
          A.push_back({x / sp, (-a) / sw});
          break;
        }
        m = m + (-w) * x;
        A.push_back({x / sp, w / sw});
        B.pop_back();
        a = a + w;
      }
    }
    return nc < 0 || !(m > -1e300) ? -1e300 : m;
  }
};
