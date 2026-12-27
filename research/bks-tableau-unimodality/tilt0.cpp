// Large tilt, uniform in the saddle 0<t<=t1 (see LARGE-TILT.md, Section 7).
// Usage: tilt0 t1 delta z1 Z2 verbose
// Every shape with m>n/5, k>n/2, s=nt>=5. Uses H(G)>=2|G|-1 for n>=18 max G and e(v)>=min(v-1,m,n/2-v).
// Lattice u=i*delta, unknown N_i=t*Nbar(floor(i delta/t)). Every bound has the form (x*lam+y)/t-c with
// lam=t*E. Every number that enters a bound is an outward rounded interval or an end of one (see ivl.h).
#include "ivl.h"
#include "lpdual.h"
#include <array>
using namespace std;
typedef array<R, 3> A3;
struct Cell {
  R G, C, M;
  I dz;
  vector<A3> lo;
};
struct Bin {
  R s1, s2, p, YP, df, lam0;
  int nf;
  VI e, ish;
  D l, u;
  vector<Cell> Q;
};
int main(int ac, char** av) {
  ivl_init();
  need(ac == 6, "arguments");
  const R t1 = atof(av[1]), de = atof(av[2]);
  const int verb = atoi(av[5]);
  const I half(.5), T1(t1), dl_(de);
  // The grid of z consists of the points 2f/delta for doubles f.
  const R f1 = atof(av[3]) * de / 2, fe = atof(av[4]) * de / 2;
  auto zof = [&](R f) { return I(2) * I(f) / dl_; };
  const I z1 = zof(f1), Z2 = zof(fe);
  need(t1 > 0 && de >= 2 * t1 && z1.lo() > 0 && z1.hi() < 1 && Z2.hi() <= (PI / T1).lo(), "parameters");
  LP lp;
  lp.init((int)ceil(40 / de));
  const int V = lp.V;
  const D z0(V + 2, 0);
  VI U(V + 1), LU(V + 1), F2i(V + 1), Em1(V + 1), Ea(V + 1), ish(V + 1);
  D f2l = z0, f2h = z0, f3h = z0, f4h = z0, f5h = z0;  // f2h, ... at the left end of ((i-1)delta,i delta]
  f2h[1] = 1;
  f3h[1] = 2;
  f4h[1] = F4up(I(0));
  f5h[1] = F5up(I(0));
  for (int i = 1; i <= V; i++) {
    const I x = I(i) * dl_ / T1, y = I(i + 1) * dl_ / T1;
    lp.g[i] = (y * (y + I(1)) / ((x - I(1)) * x)).hi();
    U[i] = I(i) * dl_;
    F2i[i] = F2(U[i]);
    Em1[i] = Expm1(U[i]);
    Ea[i] = Exp(-U[i]);
    ish[i] = I(1) / sq(Sinh(U[i] * half));
    f2l[i] = F2i[i].lo();
    if (i < V) {
      f2h[i + 1] = F2i[i].hi();
      f3h[i + 1] = F3(U[i]).hi();
      f4h[i + 1] = F4up(U[i]);
      f5h[i + 1] = F5up(U[i]);
    }
    if (i > 1) LU[i] = Log(I(i) / I(i - 1));
  }
  // z^2 f2/2-R and z/(e^u-1)-arg at u=i delta, z=2f/delta
  auto centred = [&](R f, const Trig& T, VI& Dv, VI& Xv) {
    const I z = zof(f), z2 = sq(z) * half;
    for (int i = 1; i <= V; i++) {
      const I s = T.s[i], s2 = sq(s), eu = Ea[i];
      Dv[i] = z2 * F2i[i] - half * Log1p(s2 * ish[i]);
      Xv[i] = I(2 * i) * I(f) / Em1[i] - FastAtan(I(2) * eu * s * T.c[i] / (Em1[i] * eu + I(2) * eu * s2));
    }
  };
  // enclosures for u in ((i-1)delta, i delta] and z between the grid points with values A and B
  auto encD = [&](const VI& A, const VI& B, I zb, D& lo, D& hi) {
    const R z2 = sq(zb).hi(), z4 = pw(zb, 4).hi();
    for (int i = 1; i <= V; i++) {
      const R cap = z4 * f4h[i] / 24,
              w = i > 1 ? LU[i].hi() * min(z4 * max(f5h[i] / 24, f4h[i] / 6), z2 * max(f2h[i], f3h[i] / 2))
                        : cap;
      hi[i] = min(cap, B[i].hi() + w);
      lo[i] = max(0., -(-A[i].lo() + w));
    }
  };
  auto encX = [&](const VI& A, const VI& B, I zb, D& lo, D& hi) {
    const R z3 = pw(zb, 3).hi();
    for (int i = 1; i <= V; i++) {
      const R cap = z3 * f3h[i] / 6, w = i > 1 ? LU[i].hi() * z3 * max(f4h[i] / 6, f3h[i] / 2) : cap;
      hi[i] = min(cap, B[i].hi() + w);
      lo[i] = max(0., -(-A[i].lo() + w));
    }
  };
  // R(u,z) for u in ((i-1)d,i d], z in [za,zb]. A and B hold sin(i fa), sin(i fb) with fa<=d za/2 and
  // fb>=d zb/2, and h holds 1/sinh^2(i d/2).
  auto encR = [&](int i, R fa, R fb, const VI& A, const VI& B, const VI& h, I zb2, R& lo, R& hi) {
    const R xa = (I(i - 1) * I(fa) / PI).lo(), xb = (I(i) * I(fb) / PI).hi();
    if (xb <= .5) {  // R decreases in u and increases in z
      lo = (half * Log1p(sq(A[i]) * h[i])).lo();
      hi = (half * Log1p(i > 1 ? sq(B[i - 1]) * h[i - 1] : zb2)).hi();
      return;
    }
    const I a = sq(A[i - 1]), b = sq(B[i]);
    R mn = min(a.lo(), b.lo()), mx = min(1., max(a.hi(), b.hi()));
    if (floor(xb) > floor(xa)) mn = 0;
    if (floor(xb + .5) > floor(-(-xa - .5))) mx = 1;
    lo = (half * Log1p(I(max(0., mn)) * h[i])).lo();
    hi = (half * Log1p(i > 1 ? imin(zb2, I(mx) * h[i - 1]) : zb2)).hi();
  };
  D pl = z0, ph = z0;  // M(psi) >= y/t-c for pl<=psi<=ph
  // Charges for u>40, where all functions are below 5e-13 exp(-0.9(u-40)).
  auto LB = [&](R& y, R& c) {
    pl[V + 1] = 1e-11;
    ph[V + 1] = 0;
    const R m = lp.bound(pl);
    if (!(m > -1e299)) return false;
    R s = 0, pv = 0;
    for (int i = 1; i <= V; i++) {
      s += ph[i];
      pv += max(0., ph[i + 1] - ph[i]);
    }
    y = -(-m + s * de + 1e-10);
    c = pv + 1e-9;
    return true;
  };
  vector<Bin> bins;
  for (R x = 5;;) {
    Bin B;
    B.s1 = x;
    B.s2 = x < 40 ? x * (x < 8 ? 1.12 : x < 16 ? 1.3 : 1.7) : -1;
    const I s1(x), s5 = s1 / I(5), s2 = s1 * half;
    B.l = B.u = z0;
    B.e.assign(V + 1, I(0));
    I lam(-1e-9);
    for (int i = 1; i <= V; i++) {
      B.e[i] = pos(imin(imin(U[i] - I(2) * T1, s5), s2 - U[i]));
      B.l[i] = max(B.l[i - 1], (U[i] - T1 + B.e[i]).lo());
      B.u[i] = B.s2 < 0 ? 1e300 : max(U[i].hi(), B.s2);
      const R d = (B.e[i] - B.e[i - 1]).lo();
      lam += I(d) * I(d > 0 ? f2l[i] : f2h[i]);
    }
    need(B.e[V].hi() <= 0, "excess at the end");  // so the omitted places add a nonnegative amount
    B.lam0 = lam.lo();
    B.p = imin(s1 / I(18) - T1, dec_const(6, 10)).lo();
    need(B.lam0 > 0 && B.p > 0, "bin");
    B.YP = (-Log(Tanh(I(B.p) * half))).hi();
    B.nf = (int)ceil(B.p / min(.0025, .25 / Z2.hi()));
    B.df = (I(B.p) / I(B.nf)).lo();
    B.ish.assign(B.nf + 1, I(0));
    for (int i = 1; i <= B.nf; i++) B.ish[i] = I(1) / sq(Sinh(I(i) * I(B.df) * half));
    bins.push_back(B);
    if (B.s2 < 0) break;
    x = B.s2;
  }
  Trig A, Bt, Ag, Bg;
  VI DA(V + 1), DB(V + 1), XA(V + 1), XB(V + 1);
  A.make(f1, V, true);
  centred(f1, A, DA, XA);
  // 0<=z<=z1: D=z^4 Dt, X=z^3 Xt with Dt in [D(z1)/z1^4,f4/24], Xt in [X(z1)/z1^3,f3/6]
  D dl = z0, dh = z0, xl = z0, xh = z0;
  encD(DA, DA, z1, dl, dh);
  encX(XA, XA, z1, xl, xh);
  for (int i = 1; i <= V; i++) {
    dl[i] = (I(dl[i]) / pw(z1, 4)).lo();
    xl[i] = (I(xl[i]) / pw(z1, 3)).lo();
    dh[i] = f4h[i] / 24;
    xh[i] = f3h[i] / 6;
  }
  // 0.15<=z<=400
  D lo = z0, hi = z0, Dl = z0, Dh = z0;
  for (R f = f1; f < fe;) {
    const R zz0 = 2 * f / de;
    const R f2 = min(fe, f + min(zz0 * .05, .1) * de / 2);
    need(f2 > f, "grid");
    const I za = zof(f), zb = zof(f2), zb2 = sq(zb);
    const bool inner = zb.hi() <= 2.5;
    Bt.make(f2, V, inner);
    for (int i = 1; i <= V; i++) encR(i, f, f2, A.s, Bt.s, ish, zb2, lo[i], hi[i]);
    const int J = (int)min((R)V, floor((PI / I(f2)).lo()));
    R y2 = 0;
    for (int i = J + 1; i <= V; i++) y2 = max(y2, hi[i]);
    if (inner) {
      centred(f2, Bt, DB, XB);
      encD(DA, DB, zb, Dl, Dh);
      swap(DA, DB);
      swap(XA, XB);
    }
    R dfo = -1;
    I g(0);
    R nv = 0;
    for (auto& B : bins) {
      lp.l = B.l;
      lp.u = B.u;
      Cell q;
      q.dz = zb - za;
      q.M = Sqrt(I(1) + zb2).hi();
      if (B.df != dfo) {  // bins with the same df have the same p
        dfo = B.df;
        const R fa = (I(B.df) * za * half).lo(), fb = (I(B.df) * zb * half).hi();
        Ag.make(fa, B.nf, false);
        Bg.make(fb, B.nf, false);
        g = I(0);
        nv = 0;
        R pr = 0;
        for (int i = 1; i <= B.nf; i++) {
          R a, b;
          encR(i, fa, fb, Ag.s, Bg.s, B.ish, zb2, a, b);
          a = max(0., -(-a + B.YP));
          g += I(B.df) * I(a);
          nv += max(0., pr - a);
          pr = a;
        }
        nv += pr;
      }
      q.C = nv + max(0., (half * Log1p(zb2) - I(B.YP)).hi()) + 1e-8;
      I g2(0);
      if (B.YP > y2)
        for (int i = 1; i <= J; i++) {
          const R d = (B.e[i] - B.e[i - 1]).lo();
          g2 += I(d) * (I(min(max(d > 0 ? lo[i] : hi[i], y2), B.YP)) - I(y2));
        }
      q.G = (g + pos(g2) - I(1e-8)).lo();
      R y, c;
      if (inner) {
        const R zz = min(pw(zb, 4).hi(), zb2.hi());
        for (R c0 : {0., .03, .06, .1, .15, .22, .3, .45, .6, .8}) {
          const R a = c0 * zz;
          for (int i = 1; i <= V; i++) {
            pl[i] = -((-a) * f2l[i] + Dh[i]);
            ph[i] = a * f2h[i] + (-Dl[i]);
          }
          if (LB(y, c)) q.lo.push_back({(sq(za) * half - I(a)).lo(), y, c});
        }
      }
      if (za.lo() > .6 && za.lo() < 40) {
        const R zz = min(sq(za).lo() / 2, .8);
        for (R c0 : {.02, .05, .1, .2, .35, .6}) {
          const R a = c0 * zz;
          for (int i = 1; i <= V; i++) {
            pl[i] = -(a * f2h[i] + (-lo[i]));
            ph[i] = hi[i] + (-a) * f2l[i];
          }
          if (LB(y, c)) q.lo.push_back({a, y, c});
        }
      }
      B.Q.push_back(q);
    }
    swap(A, Bt);
    f = f2;
  }
  R gw = 1e9;
  bool ok = true;
  const I n2p = Sqrt(I(2) / PI), th = T1 * half, cth = th / Tanh(th), Emax = dec_const(217, 10) / pw(T1, 3);
  for (auto& S : bins) {
    lp.l = S.l;
    lp.u = S.u;
    vector<A3> Xp, Xm, Yp, Ym;
    R y, c;
    for (R a : {0., .03, .06, .1, .15, .22, .3, .45, .6, .8, 1.1, 1.5}) {
      for (int i = 1; i <= V; i++) pl[i] = -((-a) * f2l[i] + dh[i]), ph[i] = a * f2h[i] + (-dl[i]);
      if (LB(y, c)) Xp.push_back({a, -y, c});
    }
    for (R a : {-.1, -.05, 0., .05}) {
      for (int i = 1; i <= V; i++)
        pl[i] = -((-a) * (a > 0 ? f2l[i] : f2h[i]) + (-dl[i])), ph[i] = dh[i] + a * (a > 0 ? f2h[i] : f2l[i]);
      if (LB(y, c)) Xm.push_back({a, -y, c});
    }
    for (R a : {0., .05, .1, .17, .25, .35, .5, .8, 1.2, 2., 3.}) {
      for (int i = 1; i <= V; i++) pl[i] = -((-a) * f2l[i] + xh[i]), ph[i] = a * f2h[i] + (-xl[i]);
      if (LB(y, c)) Yp.push_back({a, -y, c});
    }
    for (R a : {0., .05}) {
      for (int i = 1; i <= V; i++) pl[i] = -((-a) * f2l[i] + (-xl[i])), ph[i] = a * f2h[i] + xh[i];
      if (LB(y, c)) Ym.push_back({a, -y, c});
    }
    // sup over [la,lb] of value/lam (lb=inf when last): entries (a lam+b)/lam are monotone
    auto rat = [&](vector<A3>& L, R la, R lb, bool last) {
      R r = 1e300;
      for (auto& q : L) {
        const I b = I(q[1]) + I(q[2]) * T1;
        r = min(r, (I(q[0]) + imax(b / I(la), last ? I(0) : b / I(lb))).hi());
      }
      need(r < 1e299, "no bound on the central part");
      return I(max(0., r));
    };
    // z>=Z2, theta<=pi
    R Gi = 0, Ci = 0;
    const I ch = Cosh((I(S.p) + T1) * half);
    for (int K = 3; K <= 14; K++) {
      I sum(0), cc(0);
      for (int k = 1; k <= K; k++) {
        const I x = I(k) / I(K) * ch;
        if (x.hi() >= 1) continue;
        const I lx = -Log(x);
        R best = 0, ba = 0, bb = 0;
        for (int bi = 1; bi <= 40; bi++) {
          const R b = lx.lo() * bi / 40, a = min(min((-(I(b) * sq(x))).lo(), 0.), (lx - I(b)).lo());
          const R v = ((I(a) + I(b) * half) * I(S.p) / I(K) - I(b) * PI / (I(2) * Z2)).lo();
          if (v > best) best = v, ba = a, bb = b;
        }
        sum += I(best);
        cc += I(-ba) + I(bb) * half * (I(1) + I(1) / I(K));
      }
      if (sum.lo() > Gi) Gi = sum.lo(), Ci = cc.hi();
    }
    const R lm = max(4 * S.lam0, 3.), Fac = 1.06;
    R w = 1e9, wl = 0, tail = 0;
    for (R la = S.lam0;; la *= Fac) {
      const bool last = la >= lm;
      const R lb = la * Fac, h = 1 / 256.;
      const I Xpr = rat(Xp, la, lb, last), Xmr = rat(Xm, la, lb, last),
              Yr = imax(rat(Yp, la, lb, last), rat(Ym, la, lb, last)), iE = T1 / I(la), sr = Sqrt(iE),
              k = I(1) - I(2) * sq(z1) * Xpr;
      // then w^2/2-w^4 Xpr t/lam increases for w<=W, so its left end values are lower bounds
      ok = ok && (I(4) * sq(z1) * Xpr).hi() <= 1;
      const R W = (z1 * Sqrt(I(la) / T1)).lo();
      I in(0);
      int i = 0;
      for (; (i + 1) * h <= W; i++) {
        const I x(i * h), xb((i + 1) * h), zz = xb * sr, psi = pw(xb, 3) * Yr * sr;
        I br = -Sqrt(I(1) + sq(zz));
        if (psi.hi() < 1.57) br = imax(br, Cos(zz * th) * Cos(psi) - zz * cth * Sin(psi));
        const R b = br.lo();
        const I g = b > 0 ? sq(xb) * half + pw(xb, 4) * Xmr * iE : pos(sq(x) * half - pw(x, 4) * Xpr * iE);
        in += I(h) * I(b) * Exp(-g);
      }
      // sup of sqrt(E)exp(-G/t+C), nondecreasing in t when G>=1.5t (for E<=21.7/t^3), G>=t/2 (for E<=lb/t)
      const I sE = Sqrt(last ? Emax : I(lb) / T1), sA = Sqrt(I(la) / T1);
      R v1 = 1e9;
      if (k.lo() > 0)
        v1 = (Sqrt(I(1) + sq(z1)) * Sqrt(PI * half / I(k.lo())) * Erfc(I(i * h) * Sqrt(I(k.lo()) * half)))
                 .hi();
      I o1(v1), o2(0);
      for (auto& q : S.Q) {
        R v = 1e9;
        const I Gt = I(q.G) / T1;
        if (Gt.lo() >= 1.5) v = min(v, (sE * Exp(I(q.C) - Gt)).hi());
        for (auto& c0 : q.lo) {
          if (!last) {
            const I r = (I(c0[0]) * I(c0[0] >= 0 ? la : lb) + I(c0[1])) / T1;
            if (r.lo() >= .5) v = min(v, (sE * Exp(I(c0[2]) - r)).hi());
          } else if (c0[0] > 0) {
            const I r1 = I(c0[0]) * I(la) / T1, r = r1 + I(c0[1]) / T1;
            if (r.lo() >= .5 && r1.lo() >= .5) v = min(v, (sA * Exp(I(c0[2]) - r)).hi());
          }
        }
        o2 += I(v) * I(q.M) * q.dz;
      }
      const I GT = I(Gi) / T1;
      const I o3 = GT.lo() > 5 ? sE * Exp(I(Ci) - GT) * pw(PI / T1 + I(1), 3) / I(3) : I(1e9);
      const R val = (n2p * (in - o1 - o2 - o3)).lo();
      if (verb > 1)
        printf("   lam=%.3f in=%.3f o1=%.4f o2=%.4f o3=%.1e X=%.3f/%.3f Y=%.3f\n", la, in.lo(), o1.hi(),
               o2.hi(), o3.hi(), Xpr.hi(), Xmr.hi(), Yr.hi());
      if (!(val >= w)) w = val, wl = la;
      if (last) {
        tail = val;
        break;
      }
    }
    printf(" s in [%.2f,%.2f) lam0=%.4f G=%.4f cells=%zu worst=%.4f at lam=%.3f; lam>=%.2f: %.4f\n", S.s1,
           S.s2, S.lam0, Gi, S.Q.size(), w, wl, lm, tail);
    fflush(stdout);
    ok = ok && w > 0 && w < 10;
    if (!(w >= gw)) gw = w;
  }
  printf("%s t<=%s worst=%.4f\n", ok ? "ok" : "FAIL", av[1], gw);
  return ok ? 0 : 1;
}
