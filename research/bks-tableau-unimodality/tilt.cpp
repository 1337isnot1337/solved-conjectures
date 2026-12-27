// Large tilt, t in [ta,tb] (see LARGE-TILT.md).
// Usage: tilt mode N0 dz ratio verbose ta:tb [ta:tb ...]
//   mode 0: H(G)>=2|G| when max G<=P0, and k>=K0 (P0, K0 from the environment, default 24 and 178).
//   mode 1: all but at most four cells in two rows. H(G)>=2|G|-1 when max G<=m-8.
//   mode 2: every shape. Only H(G)>=2|G|-1 when n>=18 max G.
// In all modes n>=max(N0,5/tb), m>=27, m>n/5, k>n/2 and nt>=5.
// Every number that enters a bound is an outward rounded interval or an end of one (see ivl.h).
#include "ivl.h"
#include "lpdual.h"
#include <array>
#include <ctime>
using namespace std;
typedef array<R, 2> A2;
struct Bin {
  int n1, n2, P;
  D e, l, u;
  R E0, K;
};
// Bounds on one cell of z or theta. For E=t^2 V:  Gamma >= x E+y (lo), Gamma <= x E+y (up),
// Psi <= x E+y (ps), -Psi <= x E+y (pm). M bounds the modulus of the bracket, [dz] encloses the length.
struct Cell {
  bool inner;
  R zb, M;
  I dz, ca, sb;
  vector<A2> lo, up, ps, pm;
};
int main(int ac, char** av) {
  ivl_init();
  need(ac > 6, "arguments");
  const int mode = atoi(av[1]), N0 = atoi(av[2]);
  const R dzr = atof(av[3]), Er = atof(av[4]);
  const int verb = atoi(av[5]);
  const int PZ = getenv("P0") ? atoi(getenv("P0")) : 24;
  const R K0 = (getenv("K0") ? atoi(getenv("K0")) : 178) - .5;
  const I half(.5), HP = PI * half;
  // Charges for the places v>V, where vt>=36 and all functions in the linear program are at most 13 f2 in
  // absolute value: TAIL per unit of N(V) there, STAIL for the sums over all integers, also of f3. The sum
  // of f4 needs a larger one.
  const R TAIL = 1e-11, STAIL = 1e-7;
  bool allok = true;
  for (int ai = 6; ai < ac; ai++) {
    R ta, tb;
    fesetround(FE_TONEAREST);
    need(sscanf(av[ai], "%lf:%lf", &ta, &tb) == 2 && 0 < ta && ta < tb && tb <= .5, "cell of t");
    fesetround(FE_UPWARD);
    const auto T0 = clock();
    const R rho = Log1p((I(tb) - I(ta)) / I(ta)).hi();
    const int n0 = max(N0, (int)ceil((I(5) / I(tb)).lo()));
    vector<Bin> bins;
    for (R x = n0;;) {
      Bin b;
      b.n1 = (int)x;
      if (x > 6 * n0) {
        b.n2 = -1;
        bins.push_back(b);
        break;
      }
      const R rr = ta < .016 ? (x < 1.6 * n0 ? 1.15
                                : x < 3 * n0 ? 1.35
                                             : 2)
                             : (x < 1.6 * n0 ? 1.08
                                : x < 3 * n0 ? 1.2
                                             : 1.6);
      const int nx = max((int)(x * rr), (int)x + 3);
      b.n2 = nx - 1;
      bins.push_back(b);
      x = nx;
    }
    LP lp;
    lp.init(max(bins.back().n1 + 5, (int)ceil(36 / ta) + 1));
    const int V = lp.V;
    for (int v = 1; v <= V; v++) lp.g[v] = (v + 2.) / v;
    const D z0(V + 2, 0);
    D f1l = z0, f1h = z0, f2l = z0, f2h = z0, f3h = z0, f4h = z0, f5h = z0, LC = z0;
    VI ish(V + 1), isl(V + 1), Ea(V + 1), Em1(V + 1), F2a(V + 1);
    R J2 = STAIL, S4 = 1e-6, S3 = STAIL;
    for (int v = 1; v <= V; v++) {
      const I ua = I(v) * I(ta), ub = I(v) * I(tb);
      F2a[v] = F2(ua);
      f1l[v] = F1(ub).lo();
      f1h[v] = F1(ua).hi();
      f2l[v] = F2(ub).lo();
      f2h[v] = F2a[v].hi();
      f3h[v] = F3(ua).hi();
      f4h[v] = F4up(ua);
      f5h[v] = F5up(ua);
      Em1[v] = Expm1(ua);
      Ea[v] = Exp(-ua);
      ish[v] = I(1) / sq(Sinh(ua * half));  // 1/sinh^2(vt/2) is at most this ...
      isl[v] = I(1) / sq(Sinh(ub * half));  // ... and at least this
      LC[v] = (half * Log1p(ish[v])).hi();
      J2 += f2h[v];
      S4 += f4h[v];
      S3 += f3h[v];
    }
    const R LCV = LC[V];
    for (auto& B : bins) {
      const int n1 = B.n1, mm = max(27, n1 / 5 + 1);
      const int P0 = mode == 0 ? PZ : mode == 1 ? mm - 8 : 0;
      B.P = max(P0, n1 / 18);
      B.e = B.l = B.u = z0;
      I E(0);
      for (int v = 1; v <= V; v++) {  // these numbers are integers or half integers and exact
        R x = 0;
        if (mode == 0 && v <= PZ) x = v;
        else if (v <= B.P) x = v - 1;
        x = max(x, min(min(v - 1., (R)mm), n1 / 2. - v));
        if (v > 1) x = max(x, B.e[v - 1] - 1);
        B.e[v] = max(0., x);
        B.l[v] = v + B.e[v];
        B.u[v] = B.n2 < 0 ? 1e300 : max(v, B.n2);
        const R d = B.e[v] - B.e[v - 1];
        E += I(d) * I(d > 0 ? f2l[v] : f2h[v]);
      }
      need(B.e[V] == 0, "excess at the end");  // so the omitted places add a nonnegative amount
      B.E0 = E.lo();
      B.K = max(mode == 0 ? K0 : 0., n1 / 2.);
      need(B.E0 > 0, "lower bound for E");
    }
    const int nb = bins.size();
    vector<vector<Cell>> C(nb);
    const R GB = 14 + 3 * log(1 / ta);
    D lo = z0, hi = z0, Dl = z0, Dh = z0, cl = z0, ch = z0, p = z0;
    auto sumup = [&](auto f) {  // rounds up when f does
      R s = STAIL;
      for (int j = 1; j <= V; j++) s += f(j);
      return s;
    };
    auto fits = [&](R c) {  // only a guide for the choice of coefficients
      R W = 0;
      for (int v = V; v >= 1; v--) {
        const R d = (lo[v] - lo[v + 1]) - c * (f2h[v] - f2h[v + 1]);
        W = d + (W < 0 ? W * lp.g[v] : W);
      }
      return W >= 0;
    };
    // The grid consists of doubles f with z=2f/ta on the inner part and theta=2f on the outer part.
    Trig A, Bt;  // at the left and the right end of the current cell
    VI DA(V + 1), DB(V + 1), XA(V + 1), XB(V + 1);
    // z^2 f2/2-R and z/(e^u-1)-arg at u=j ta, z=2f/ta
    auto centred = [&](R f, const Trig& T, VI& Dv, VI& Xv) {
      const I z = I(2) * I(f) / I(ta), z2 = sq(z) * half;
      for (int j = 1; j <= V; j++) {
        const I s = T.s[j], s2 = sq(s), eu = Ea[j];
        Dv[j] = z2 * F2a[j] - half * Log1p(s2 * ish[j]);
        Xv[j] = I(2 * j) * I(f) / Em1[j] - FastAtan(I(2) * eu * s * T.c[j] / (Em1[j] * eu + I(2) * eu * s2));
      }
    };
    bool inner = true;
    R f = 0;
    A.make(0, V, true);
    const R z00 = ta < .006 ? .004 : .01, Zs = 2.5;
    while (true) {
      Cell q;
      q.inner = inner;
      R f2;  // right end
      if (inner) {
        const R z = 2 * f / ta, dz = z < z00 ? z00 : min(z * dzr, .05);
        f2 = min(Zs, z + dz) * ta / 2;
        if (Zs * ta / 2 - f2 < 1e-9 * ta) f2 = Zs * ta / 2;
      } else {
        f2 = min(HP.hi(), f + min(f * dzr, ta * .04));
        if (HP.hi() - f2 < 1e-12) f2 = HP.hi();
      }
      need(f2 > f, "grid");
      const I za = I(2) * I(f) / I(inner ? ta : tb), zbI = I(2) * I(f2) / I(ta);
      const R fr = inner ? (I(f2) * I(tb) / I(ta)).hi() : f2;  // j theta/2 lies in j[f,fr] on the cell
      const R zb = zbI.hi(), zc = (sq(zbI)).hi(), z3 = pw(zbI, 3).hi(), z4 = pw(zbI, 4).hi();
      q.zb = zb;
      q.dz = I(2) * (I(f2) - I(f)) / I(ta);
      const int Vk = (!inner && za.lo() > 6) ? min(V, (int)(9 / ta)) : V;
      Bt.make(f2, inner ? V : Vk, inner);
      Trig Br;
      if (inner) Br.make(fr, V, false);
      const VI &SA = A.s, &SB = inner ? Br.s : Bt.s;
      const I qa = I(f) / PI, qb = I(fr) / PI;
      for (int j = Vk + 1; j <= V; j++) {
        lo[j] = 0;
        hi[j] = LC[j];
      }
      for (int j = 1; j <= Vk; j++) {
        const I a = sq(SA[j]), b = sq(SB[j]);
        const R xa = (I(j) * qa).lo(), xb = (I(j) * qb).hi();
        R mn = min(a.lo(), b.lo()), mx = min(1., max(a.hi(), b.hi()));
        if (floor(xb) > floor(xa)) mn = 0;
        if (floor(xb + .5) > floor(-(-xa - .5))) mx = 1;
        lo[j] = (half * Log1p(I(max(0., mn)) * isl[j])).lo();
        hi[j] = (half * Log1p(I(mx) * ish[j])).hi();
      }
      const int J = (int)min((R)V, floor((PI / I(fr)).lo()));
      R y2 = LCV, mxR = LCV;
      for (int j = 1; j <= V; j++) {
        mxR = max(mxR, hi[j]);
        if (j > J) y2 = max(y2, hi[j]);
      }
      if (inner) {
        if (f == 0) centred(0, A, DA, XA);
        centred(f2, Bt, DB, XB);
        for (int j = 1; j <= V; j++) {
          const R w = rho * min(z4 * max(f5h[j] / 24, f4h[j] / 6), zc * max(f2h[j], f3h[j] / 2));
          Dh[j] = min(z4 * f4h[j] / 24, DB[j].hi() + w);
          Dl[j] = max(0., -(-DA[j].lo() + w));
          const R w3 = rho * min(z3 * max(f4h[j] / 6, f3h[j] / 2), 2 * zb * max(f2h[j], f1h[j]));
          ch[j] = min(z3 * f3h[j] / 6, XB[j].hi() + w3);
          cl[j] = max(0., -(-XA[j].lo() + w3));
        }
        swap(DA, DB);
        swap(XA, XB);
      }
      const I zas = sq(za);
      R c2 = -1;
      A2 sh = {-1, 0};
      for (int bi = 0; bi < nb; bi++) {
        const Bin& B = bins[bi];
        lp.l = B.l;
        lp.u = B.u;
        q.lo.clear();
        q.up.clear();
        q.ps.clear();
        q.pm.clear();
        // levels y of R for which {j: R(jt,z)>y} is a gap set
        const R yP = LC[B.P + 1];
        R top = yP;
        I g(0);
        auto above = [&](int P, R y, R y1) {  // sum over j<=P of the part of lo[j] in [y,y1]
          I s(0);
          for (int j = 1; j <= P; j++) s += pos(I(min(lo[j], y1)) - I(y));
          return s;
        };
        if (mode == 0) {
          const R yZ = LC[PZ + 1];
          g = above(PZ, yZ, 1e300);
          if (B.P > PZ) {
            const I s = above(B.P, yP, yZ) - pos(I(min(mxR, yZ)) - I(yP));
            if (s.lo() > 0) g += s;
            else top = yZ;
          }
        } else g = pos(above(B.P, yP, 1e300) - pos(I(mxR) - I(yP)));
        if (top > y2)
          for (int j = 1; j <= J; j++) {
            const R d = B.e[j] - B.e[j - 1];
            if (d != 0) g += I(d) * (I(min(max(d > 0 ? lo[j] : hi[j], y2), top)) - I(y2));
          }
        q.lo.push_back({0, max(0., g.lo())});
        // M(psi) >= lp.bound(p)-sum of P for p<=psi<=P
        p[V + 1] = TAIL;
        if (inner) {
          for (R c : {0., .02, .04, .07, .1, .14, .2, .3, .45, .7}) {
            const R a = c * min(z4, zc);
            for (int j = 1; j <= V; j++) p[j] = -((-a) * f2l[j] + Dh[j]);
            const R m = lp.bound(p);
            if (m > -1e299)
              q.lo.push_back(
                  {(zas * half - I(a)).lo(), -(-m + sumup([&](int j) { return a * f2h[j] + (-Dl[j]); }))});
          }
          for (R c : {-.12, -.06, -.03, 0., .03}) {
            const R a = c * min(z4, zc);
            for (int j = 1; j <= V; j++) p[j] = -((-a) * (a > 0 ? f2l[j] : f2h[j]) + (-Dl[j]));
            const R m = lp.bound(p);
            if (m > -1e299)
              q.up.push_back({(sq(zbI) * half + I(a)).hi(),
                              sumup([&](int j) { return Dh[j] + a * (a > 0 ? f2h[j] : f2l[j]); }) + (-m)});
          }
          for (R c : {0., .03, .06, .1, .17, .25, .35, .5, .8}) {
            const R a = c * z3;
            for (int j = 1; j <= V; j++) p[j] = -((-a) * f2l[j] + ch[j]);
            const R m = lp.bound(p);
            if (m > -1e299) q.ps.push_back({a, sumup([&](int j) { return a * f2h[j] + (-cl[j]); }) + (-m)});
          }
          for (R c : {0., .05}) {
            const R a = c * z3;
            for (int j = 1; j <= V; j++) p[j] = -((-a) * f2l[j] + (-cl[j]));
            const R m = lp.bound(p);
            if (m > -1e299) q.pm.push_back({a, sumup([&](int j) { return a * f2h[j] + ch[j]; }) + (-m)});
          }
          q.ca = Cos(I(fr));
          q.sb = Sin(I(fr)) / Tanh(I(ta) * half);
        }
        auto addR = [&](R a) {
          for (int j = 1; j <= V; j++) p[j] = -(a * f2h[j] + (-lo[j]));
          const R m = lp.bound(p);
          if (m <= -1e299) return false;
          q.lo.push_back({a, -(-m + sumup([&](int j) { return hi[j] + (-a) * f2l[j]; }))});
          return true;
        };
        auto cone = [&]() {
          R a = 0, b = min(zc + 1, 8.);
          for (int i = 0; i < 22 && b - a > 1e-5 * b + 1e-14; i++) {
            const R c = (a + b) / 2;
            if (fits(c)) a = c;
            else b = c;
          }
          return a;
        };
        if (!inner && q.lo[0][1] > GB) {
          // The constant bound is ample. One linear bound, valid for every bin, for very large E.
          if (sh[0] < 0) {
            const size_t k0 = q.lo.size();
            lp.l = bins[0].l;
            lp.u = bins.back().u;
            bool got = false;
            for (R c : {.3, .15, .07, .03, .01})
              if (addR(c * min(1., zc / 8))) {
                got = true;
                break;
              }
            if (!got) {
              const R c = cone();
              for (R x : {.8, .5, .2})
                if (c > 0 && addR(x * c)) {
                  got = true;
                  break;
                }
            }
            sh = got ? q.lo.back() : A2{0, 0};
            q.lo.resize(k0);
            lp.l = B.l;
            lp.u = B.u;
          }
          if (sh[0] > 0) q.lo.push_back(sh);
        } else {
          if (c2 < 0) c2 = cone();
          for (R c : {.15, .35, .6, .85, 1.}) addR(c * c2);
          if (ta > .05 && zb > .8) {
            const R zz = min(zas.lo(), 1.) / 2;
            for (R c : {.05, .12, .25, .5, .9}) {
              const R a = c * zz;
              for (int j = 1; j <= V; j++) p[j] = -(a * f1h[j] + (-lo[j]));
              const R m = lp.bound(p);
              if (m <= -1e299) break;
              const I y =
                  I(m) + I(a) * I(ta) * I(B.K) - I(sumup([&](int j) { return hi[j] + (-a) * f1l[j]; }));
              q.lo.push_back({0, y.lo()});
            }
          }
        }
        // |M|^2=1+sin^2(theta/2)/sinh^2(t/2) with theta/2<=pi/2
        q.M = Sqrt(I(1) + sq(imin(I(1), fr < 1.57 ? Sin(I(fr)) : I(1))) * ish[1]).hi();
        C[bi].push_back(q);
      }
      swap(A, Bt);
      f = f2;
      if (inner && f >= Zs * ta / 2) inner = false;
      else if (!inner && f >= HP.hi()) break;
    }
    // c with sum_H s k <= c sum_H f2 for every sequence of hook counts with the growth condition
    auto ratio = [&](const D& k, R s) {
      R a = 0, b = 20;
      auto valid = [&](R c) {
        R W = 0, pr = -1e-9;  // W is minus the value function, pr=-(c f2-s k) at v+1. The charge covers v>V.
        for (int v = V; v >= 1; v--) {
          const R x = (-c) * f2l[v] + s * k[v], y = c * f2l[v] + (-s) * k[v];
          W = (v == V ? x + 1e-9 : x + pr) + (W > 0 ? W * lp.g[v] : W);
          pr = y;
        }
        return W <= 0;
      };
      for (int i = 0; i < 40; i++) {
        const R c = (a + b) / 2;
        if (valid(c)) b = c;
        else a = c;
      }
      need(valid(b), "ratio");
      return b;
    };
    const R C4 = ratio(f4h, (I(1) / I(24)).hi()), C3 = ratio(f3h, 1);
    R gw = 1e9, gE = 0, gt = 1e9, gEm = 0;
    int gn = 0;
    const I n2p = Sqrt(I(2) / PI), thb = I(tb) * half, cth = thb / Tanh(thb);
    for (int bi = 0; bi < nb; bi++) {
      const Bin& B = bins[bi];
      auto& Q = C[bi];
      // E>=Em, with w=sqrt(E) z on the central arc
      R Em = max(400., 12 / ta), tail = -9;
      while (true) {
        const I iE = I(1) / I(Em), rE = Sqrt(iE), W(2.25), r1 = I(1) + I(J2) * iE;
        const I kc = I(2) * I(C4) * r1;  // Gamma >= w^2/2 (1-kc z^2)
        const I k0 = pos(I(1) - sq(W * rE) * kc);
        const I c3 = imax(I(C3) * r1, I(S3) * iE) * rE / I(6);
        I in(0);
        bool ok = true;
        const I h = I(1) / I(128);
        for (int i = 0; i < 288; i++) {
          const I w = I(i + 1) * h, w0 = I(i) * h, x = w * rE, ps = pw(w, 3) * c3;
          if (!(ps.hi() < 1.57)) {
            ok = false;
            break;
          }
          const I br = Cos(x * thb) * Cos(ps) - x * cth * Sin(ps);
          const R b = br.lo();
          in += b > 0 ? h * I(b) * Exp(-(sq(w) * half + pw(x, 4) * I(S4) / I(24)))
                      : h * I(b) * Exp(-(sq(w0) * half * k0));
        }
        int zi = 0;
        I k(0);
        for (int i = 2; i < 100; i++) {
          const I kk = I(1) - sq(I(i) / I(100)) * kc;
          if (!(kk.lo() >= .8)) break;
          k = kk;
          zi = i;
        }
        const I z1 = I(zi) / I(100);
        ok = ok && zi > 0 && (W * rE).hi() <= z1.lo();
        if (ok) {
          const I kl(k.lo());
          I out = Sqrt(I(1) + sq(z1)) * Sqrt(HP / kl) * Erfc((W * Sqrt(kl * half)).lo());
          for (auto& c : Q) {
            if (c.zb <= z1.lo()) continue;
            R best = 1e300;
            const R G = max(c.lo[0][1], 0.);
            for (auto& x : c.lo)
              if (x[0] > 1e-12) {
                const I X(x[0]), Y(x[1]);
                const I Ec = imax(imax(I(Em), (I(G) - Y) / X), half / X), e = imax(I(G), X * I(Em) + Y);
                best = min(best, (Sqrt(Ec) * Exp(-e)).hi());
              }
            if (!(best < 1e200)) {
              ok = false;
              break;
            }
            out += I(best) * I(c.M) * c.dz;
          }
          if (ok) tail = (n2p * (in - out)).lo();
        }
        if (tail > .15 || Em > 1e6) break;
        Em *= 1.5;
      }
      R worst = 1e9, wE = 0;
      for (R E = B.E0; E < Em;) {
        const R Eb = E * Er;
        I S(0);
        for (auto& c : Q) {
          R gl = 0;
          for (auto& x : c.lo) gl = max(gl, (I(x[0]) * I(x[0] >= 0 ? E : Eb) + I(x[1])).lo());
          I br(-c.M);
          if (c.inner) {
            R a = 1e9, b = 1e9, gu = 1e9;
            for (auto& x : c.ps) a = min(a, x[0] * Eb + x[1]);
            for (auto& x : c.pm) b = min(b, x[0] * Eb + x[1]);
            for (auto& x : c.up) gu = min(gu, x[0] * Eb + x[1]);
            const R ps = max(max(a, b), 0.);
            if (ps < 1.57) br = imax(br, c.ca * Cos(I(ps)) - c.sb * Sin(I(ps)));
            if (br.lo() >= 0) {
              S += I(br.lo()) * Exp(I(-max(gu, 0.))) * c.dz;
              continue;
            }
          }
          S += I(br.lo()) * (gl > 60 ? I(0, 1e-26) : Exp(I(-gl))) * c.dz;  // e^-60<10^-26
        }
        const R net = (n2p * Sqrt(I(E)) * S).lo();
        if (!(net >= worst)) worst = net, wE = E;
        E = Eb;
      }
      if (verb)
        printf("  n=%d..%d P=%d E0=%.2f worst=%.4f at E=%.1f; E>=%.0f: %.4f\n", B.n1, B.n2, B.P, B.E0, worst,
               wE, Em, tail);
      if (!(worst >= gw)) gw = worst, gE = wE, gn = B.n1;
      if (!(tail >= gt)) gt = tail, gEm = Em;
    }
    const bool ok = gw > 0 && gt > 0 && gw < 10 && gt < 10;
    allok &= ok;
    printf("%s %d [%s] n>=%d cells=%zu worst=%.4f (n>=%d,E=%.1f) tail=%.4f (E>=%.0f) %.0fs\n",
           ok ? "ok" : "FAIL", mode, av[ai], n0, C[0].size(), gw, gn, gE, gt, gEm, (clock() - T0) / 1e6);
    fflush(stdout);
  }
  return allok ? 0 : 1;
}
