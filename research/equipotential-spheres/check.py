#!/usr/bin/env python3
"""Checks for PROOF.md. The proof does not depend on them. Needs numpy for part 4.

1. Bracket relations (2) in exact arithmetic.
2. Theorem B: ellipsoids E_{a,b} in exact rational arithmetic.
   Theorem A: balls in exact rational arithmetic.
3. Theorem D: convexity and the angle condition for alpha = pi/3.
4. Theorem 1: for ellipsoids in general position and polynomials e of degree
   at most 4, the solutions of (1) are only the affine functions.
"""
import math, random
from fractions import Fraction as F

rnd = random.Random(1)

# 1. A field acts on the frame matrix from the right: g' = gE.
def field(*pairs):                       # (i, j, s): column i has derivative s * column j
    E = [[0] * 3 for _ in range(3)]
    for i, j, s in pairs:
        E[j][i] = s
    return E
mul = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
br = lambda A, B: [[x - y for x, y in zip(r, s)] for r, s in zip(mul(A, B), mul(B, A))]
X = field((0, 1, 1), (1, 0, -1)); H = field((0, 2, 1), (2, 0, -1)); V = field((1, 2, 1), (2, 1, -1))
assert br(X, H) == V and br(V, X) == H and br(V, H) == [[-x for x in r] for r in X]
print("1. brackets: ok")

# 2. Rational frames from integer quaternions.
dot = lambda x, y: sum(p * q for p, q in zip(x, y))
def frame():
    while True:
        a, b, c, d = (rnd.randint(-9, 9) for _ in range(4))
        N = a*a + b*b + c*c + d*d
        if N:
            break
    M = [[a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)],
         [2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)],
         [2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]]
    return [[F(M[i][j], N) for i in range(3)] for j in range(3)]
count = 0
for _ in range(300):
    while True:
        b = [F(rnd.randint(-9, 9), 10) for _ in range(3)]
        a = F(rnd.randint(1, 30), 10)
        if dot(b, b) < 1 and dot(b, b) < a * a:
            break
    P, n, q = frame()
    c, s_ = F(3, 5), F(4, 5)
    l = a + dot(b, P)
    for w in (n, q, [c*x + s_*y for x, y in zip(n, q)]):
        assert dot(w, w) == 1 and dot(w, P) == 0
        s, t = l / (1 - dot(b, w)), l / (1 + dot(b, w))
        assert s > 0 and t > 0
        for x in ([p + s*y for p, y in zip(P, w)], [p - t*y for p, y in zip(P, w)]):
            assert dot(x, x) - 1 == (a + dot(b, x)) ** 2          # both ends lie on the boundary
        assert 1/s + 1/t == 2/l
        count += 1
x = [F(1, 3), F(-2, 7), F(5, 11)]                                 # the example in Theorem B
assert dot(x, x) - 1 - (1 + x[2]/2)**2 == x[0]**2 + x[1]**2 + F(3, 4)*(x[2]-F(2, 3))**2 - F(7, 3)
for _ in range(300):                                              # balls: s and -t are the roots
    P, n, q = frame()
    c = [F(rnd.randint(-9, 9), 7) for _ in range(3)]
    R2 = dot(c, c) + 4 + 4 * max(map(abs, c)) * 2
    Pc = [p - y for p, y in zip(P, c)]
    for w in (n, q):
        # |P + r w - c|^2 = R2 is r^2 + 2 r <w,P-c> + |P-c|^2 - R2 = 0
        assert dot(Pc, Pc) - R2 < 0                               # product of the roots is -st
print("2. exact chords of", count, "ellipsoid sections: ok")

# 3. alpha = pi/3, 1/rho = cos(pi/6 + eps cos 3 phi)
eps = 0.05
beta = lambda f: math.pi/6 + eps * math.cos(3*f)
worst = 0; conv = 9
for i in range(20000):
    f = 2*math.pi*i/20000
    g, g1, g2 = beta(f), -3*eps*math.sin(3*f), -9*eps*math.cos(3*f)
    conv = min(conv, math.cos(g)*(1 - g1*g1) - math.sin(g)*g2)
    A = [math.cos(f)/math.cos(g), math.sin(f)/math.cos(g)]
    h = f + math.pi/3; k = beta(h)
    B = [math.cos(h)/math.cos(k), math.sin(h)/math.cos(k)]
    d = abs(A[0]*B[1] - A[1]*B[0]) / math.dist(A, B)              # distance of the line AB from O
    foot = -(A[0]*(B[0]-A[0]) + A[1]*(B[1]-A[1])) / math.dist(A, B)**2
    assert 0 < foot < 1
    worst = max(worst, abs(d - 1))
assert conv > 0.4 and worst < 1e-12
print("3. alpha = pi/3: convex, min of h+h'' = %.3f, tangency error %.1e" % (conv, worst))

# 4. Nullity of (1) for polynomials e on the boundary of a body in general position.
import numpy as np
rng = np.random.default_rng(3)
def monomials(deg):
    # Modulo the equation of the ellipsoid z^2 can be removed.
    return [(i, j, k) for k in (0, 1) for i in range(deg+1) for j in range(deg+1-i) if i+j+k <= deg]
def nullity(M, c, deg, rows=1200, dirs=3):
    """Ellipsoid (x-c)^T M (x-c) = 1. Unknown: coefficients of e. m is eliminated by differences."""
    mons = monomials(deg)
    ev = lambda p: np.array([p[0]**i * p[1]**j * p[2]**k for i, j, k in mons])
    out = []
    for _ in range(rows):
        P = rng.normal(size=3); P /= np.linalg.norm(P)
        n = np.cross(P, rng.normal(size=3)); n /= np.linalg.norm(n); q = np.cross(P, n)
        vals = []
        for t in rng.uniform(0, math.pi, size=dirs):
            w = math.cos(t)*n + math.sin(t)*q
            a, b, d = w@M@w, w@M@(P-c), (P-c)@M@(P-c) - 1
            assert d < 0
            r = math.sqrt(b*b - a*d); s, u = (-b+r)/a, (b+r)/a
            vals.append((u*ev(P+s*w) + s*ev(P-u*w)) / (s+u))
        out += [v - vals[0] for v in vals[1:]]
    sv = np.linalg.svd(np.array(out), compute_uv=False)
    sv /= sv[0]
    return len(mons), int((sv < 1e-10).sum()), sv
for deg in (2, 3, 4):
    Q, _ = np.linalg.qr(rng.normal(size=(3, 3)))
    M = Q @ np.diag([1/2.0**2, 1/2.6**2, 1/3.1**2]) @ Q.T
    N, k, sv = nullity(M, np.array([0.2, -0.3, 0.25]), deg)
    print("4. degree %d: %d unknowns, nullity %d, smallest nonzero singular value %.1e" % (deg, N, k, sv[-k-1]))
    assert k == 4
print("all checks passed")
