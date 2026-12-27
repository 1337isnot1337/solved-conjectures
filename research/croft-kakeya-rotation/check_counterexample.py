#!/usr/bin/env python3
"""Numerical cross-check of PROOF.md in dimension three (not part of the proof).

Builds one explicit profile f, then tests with high-precision arithmetic:
  A. the inequalities (p1)-(p4) and Lemma 1 on a grid with adversarial angles,
  B. Lemma 2 for sampled axes v,
  C. convexity of S through its principal radii of curvature,
  D. Lemma 3: the exact support function of S_v + w against every half-space of K used,
  E. Lemma 4: the two contact points lie in S_v, and the stated height bound.
"""
import random, sys
from mpmath import mp, mpf, sin, cos, pi, log, sqrt, acos, floor, atan2
mp.dps = 60
H = mpf(2)**-12
r = lambda n: mpf(16)**-n
s = lambda n: mpf(169)/255*r(n)**2
lam = lambda n: H*s(n)/8
LN16 = log(16)

def level(t):
    n = int(floor(-log(t)/LN16))
    while t > r(n): n -= 1
    while t <= r(n+1): n += 1
    return n                                   # r_{n+1} < t <= r_n
def p(t):
    if t == 0: return mpf(0)
    n = level(t); lo, hi = 3*r(n+1), r(n)
    if t <= lo: return s(n+1)
    m = (lo+hi)/2
    return s(n+1)+2*(t-lo)**2 if t <= m else s(n)-2*(hi-t)**2
def dp(t):
    if t == 0: return mpf(0)
    n = level(t); lo, hi = 3*r(n+1), r(n)
    return mpf(0) if t <= lo else 4*min(t-lo, hi-t)
def g(t): return mpf(0) if t == 0 else 40*t*t*sin(pi*log(t)/LN16)**2
def dg(t):
    if t == 0: return mpf(0)
    a = pi*log(t)/LN16
    return 80*t*sin(a)**2 + 40*t*sin(2*a)*pi/LN16
q = lambda t: g(t)-H*p(t)
dq = lambda t: dg(t)-H*dp(t)

A0, B0 = mpf(1)/4, pi-mpf(1)/4
def hermite(t):
    L = B0-A0; x = (t-A0)/L
    y0, y1, m0, m1 = p(A0)-1, q(A0), dp(A0)*L, -dq(A0)*L
    v = (2*x**3-3*x**2+1)*y0+(x**3-2*x**2+x)*m0+(-2*x**3+3*x**2)*y1+(x**3-x**2)*m1
    d = ((6*x**2-6*x)*y0+(3*x**2-4*x+1)*m0+(-6*x**2+6*x)*y1+(3*x**2-2*x)*m1)/L
    return v, d
BUMP = mpf(12)
def f(t):
    if t <= A0: return p(t)-1
    if t >= B0: return q(pi-t)
    x = (t-A0)*(B0-t)
    return hermite(t)[0]+BUMP*x*x
def df(t):
    if t <= A0: return dp(t)
    if t >= B0: return -dq(pi-t)
    x = (t-A0)*(B0-t)
    return hermite(t)[1]+2*BUMP*x*(A0+B0-2*t)

dot = lambda a, b: sum(x*y for x, y in zip(a, b))
norm = lambda a: sqrt(dot(a, a))
def ang(a, b):
    c = (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    return atan2(norm(c), dot(a, b))
axis = lambda R, ph: (cos(R), sin(R)*cos(ph), sin(R)*sin(ph))
u = lambda n, sg: (cos(2*r(n)), sg*sin(2*r(n)), mpf(0))

def main():
    rnd = random.Random(24); fails = 0
    def need(ok, msg):
        nonlocal fails
        if not ok: fails += 1; print("FAIL", msg)
    # (1) positivity, and joins
    eta = min(f(t)+f(pi-t)+1 for t in [mpf(1)/8+(pi-mpf(1)/4)*k/3000 for k in range(3001)])
    need(eta > 0, "(1)"); print("min of (1) on the grid:", mp.nstr(eta, 6))
    # A. Lemma 1
    worst = {}
    for n in range(2, 6):
        for k in range(2500):
            e = mpf(rnd.uniform(-1.6, float(-log(4*r(n))/LN16)))
            R = min(r(n)*mpf(16)**e, A0) if k % 10 else r(rnd.randint(n-1, n+3))
            lo, hi = abs(R-2*r(n)), min(R+2*r(n), A0)
            th = lo if k % 3 == 0 else hi if k % 3 == 1 else lo+(hi-lo)*mpf(rnd.random())
            if th > A0 or R > A0: continue
            for c in (mpf(1)/2, mpf(1)):
                val = (p(th)-s(n))+c*(q(R)+H*s(n))
                need(val >= 0, f"Lemma 1 n={n} R={R}")
                if not (r(n)/2 < R < 2*r(n)):
                    need(val >= lam(n), f"Lemma 1 slack n={n} R={R}")
                    worst[n] = min(worst.get(n, mpf(10)), val/lam(n))
    print("Lemma 1: least slack over lambda_n:", {n: mp.nstr(x, 5) for n, x in worst.items()})
    # C. convexity: radii 1-eps(f+f'') and 1-eps(f+f' cot)
    top = mpf(0); d = mpf(10)**-25
    for k in range(6000):
        t = mpf(10)**mpf(rnd.uniform(-7, 0.19)) if k % 2 else mpf(rnd.uniform(1e-3, 3.1405))
        if k % 4 == 1: t = pi-t
        f2 = (df(t+d)-df(t-d))/(2*d)
        top = max(top, abs(f(t)+f2), abs(f(t)+df(t)*cos(t)/sin(t)), abs(f(t)), abs(df(t)))
    eps = mpf(10)**-4
    need(eps*top < mpf(1)/8, "convexity"); print("sup of |f|,|f'|, curvature terms:", mp.nstr(top, 6), " eps =", mp.nstr(eps, 3))
    # B, D. Lemmas 2 and 3
    N1, N2 = 3, 9
    kap = {n: eps*lam(n)/2 for n in range(N1, N2+1)}
    b = {n: 1+eps*(1-s(n)+cos(2*r(n))*H*s(n)) for n in kap}
    S = lambda v, y: norm(y)*(1-eps*f(ang(y, v)))
    least = mpf(10)
    for k in range(1500):
        m = k % 5
        if m == 0: R = r(rnd.randint(N1, N2))
        elif m == 1: R = mpf(16)**mpf(rnd.uniform(-N2-1, 0.4))
        elif m == 2: R = pi-mpf(16)**mpf(rnd.uniform(-N2-1, 0.4))
        elif m == 3: R = pi-3*r(rnd.randint(N1, N2))*mpf(rnd.choice([1, 1/3]))
        else: R = mpf(rnd.uniform(0, 3.14159))
        R = min(max(R, mpf(0)), pi)
        ph = [mpf(0), pi, mpf(rnd.uniform(0, 6.283)), pi/2][k % 4]; v = axis(R, ph)
        zeta = 0
        for n in kap:
            if r(n)/2 < R < 2*r(n): zeta = (-1)**(n+1)
        w = (-eps*f(pi-R), mpf(0), mpf(zeta))
        need(abs(-S(v, (mpf(-1), mpf(0), mpf(0)))+w[0]+1) < mpf(10)**-45, "e1 half-space")
        for n in kap:
            for sg in (1, -1):
                un = u(n, sg); L = f(ang(un, v))+cos(2*r(n))*(f(pi-R)+H*s(n))-s(n)+1
                need(L > -mpf(10)**-45, f"Lemma 2 n={n} R={R}")
                if not (r(n)/2 < R < 2*r(n)): need(L >= lam(n), f"Lemma 2 slack n={n} R={mp.nstr(R,8)}")
                U = (un[0], un[1], (-1)**n*kap[n])
                gap = (b[n]-kap[n]/2-S(v, U)-dot(w, U))/kap[n]
                need(gap >= 0, f"Lemma 3 n={n} R={mp.nstr(R,8)}"); least = min(least, gap)
    print("Lemma 3: least gap over kappa_n:", mp.nstr(least, 6))
    # E. Lemma 4
    for k in range(400):
        n = rnd.randint(N1, N2); v = axis(r(n), mpf(rnd.uniform(0, 6.2832)))
        for sg in (1, -1):
            x = tuple((1+eps*(1-s(n)))*c for c in u(n, sg))
            need(abs(S(v, u(n, sg))-dot(x, u(n, sg))) < mpf(10)**-45, "contact value")
            for j in range(6):
                z = [mpf(rnd.gauss(0, 1)) for _ in range(3)]
                if j % 2: z = [a+mpf(10)**-rnd.randint(1, 12)*c for a, c in zip(u(n, sg), z)]
                need(S(v, z)-dot(x, z) > -mpf(10)**-45, "contact point outside S_v")
        need(abs(-eps*f(pi-r(n))-eps*H*s(n)) < mpf(10)**-45, "w1 bound")
    print("failures:", fails); return 1 if fails else 0
if __name__ == "__main__": sys.exit(main())
