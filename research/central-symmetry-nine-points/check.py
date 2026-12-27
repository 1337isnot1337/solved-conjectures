"""Exact integer check of the nine-point example in PROOF.md, and a random test of Theorem 1. Standard library only.

ok(X, p) says whether every point of X lies on the boundary of conv(X and p - X), so whether p/2 is a possible centre.
"""
import random
from fractions import Fraction as Q
from itertools import combinations

def cr(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def hull(P):
    P = sorted(set(P)); L = []; U = []
    for p in P:
        while len(L) > 1 and cr(L[-2], L[-1], p) <= 0: L.pop()
        L.append(p)
    for p in reversed(P):
        while len(U) > 1 and cr(U[-2], U[-1], p) <= 0: U.pop()
        U.append(p)
    return L[:-1] + U[:-1]

def ok(X, p):
    H = hull(list(X) + [(p[0]-x[0], p[1]-x[1]) for x in X]); n = len(H)
    return all(any(cr(H[i], H[(i+1) % n], x) <= 0 for i in range(n)) for x in X)

# Part 1: the example
rot = lambda z: (-z[1], z[0]-z[1])
def orbit(z): return [z, rot(z), rot(rot(z))]
A, B, C = orbit((17, 0)), orbit((21, 14)), orbit((14, 21)); X = A + B + C
assert len(hull(X)) == 9
for i in range(3):
    a, b, c = A[i], B[(i+1) % 3], C[(i+1) % 3]
    H = hull([b, c, (-b[0], -b[1]), (-c[0], -c[1])])
    assert len(H) == 4 and all(cr(H[j], H[(j+1) % 4], a) > 0 for j in range(4))
centre = {}
for Z, p in ((A, (1, 0)), (B, (-1, -1)), (C, (-1, -1))):
    for z, q in zip(Z, orbit(p)): centre[z] = q
for z, p in centre.items():
    Y = [x for x in X if x != z]
    assert ok(Y, p)
    H = hull(Y + [(p[0]-x[0], p[1]-x[1]) for x in Y])
    if z in (A[0], B[0], C[0]): print('without', z, 'p =', p, 'polygon', H)
print('example: nine points without a centre, every eight have one')

# Part 2: random sets. Possible centres are searched at the crossings of the lines <p,u> = g(u), u normal to an edge.
def has_centre(X):
    H = hull(X)
    if len(H) < len(set(X)): return None
    L = []
    for i in range(len(H)):
        s, t = H[i], H[(i+1) % len(H)]; u = (t[1]-s[1], s[0]-t[0])
        v = [x[0]*u[0] + x[1]*u[1] for x in X]; L.append((u, max(v) + min(v)))
    for (u, g), (w, h) in combinations(L, 2):
        d = u[0]*w[1] - u[1]*w[0]
        if d and ok(X, (Q(g*w[1]-h*u[1], d), Q(u[0]*h-w[0]*g, d))): return True
    return False

random.seed(1); tested = bad = 0
import math
while tested < 60:
    n = 10; an = sorted(random.uniform(0, 2*math.pi) for _ in range(n)); r = random.choice((20, 40, 80))
    P = list({(round(r*math.cos(t)*random.uniform(.93, 1.07)), round(r*math.sin(t)*random.uniform(.93, 1.07))) for t in an})
    if len(P) < n or has_centre(P) is not False: continue
    tested += 1
    if not any(has_centre([x for x in P if x != z]) is False for z in P): bad += 1
print('random ten-point sets without a centre:', tested, 'and those in which no nine points already lack one:', bad)
assert bad == 0
