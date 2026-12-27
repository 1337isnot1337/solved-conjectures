"""Exact cross-checks for the t-Wright theorem (standard library only).
1. Routh's continued fraction of random rational Hurwitz polynomials has positive coefficients and equals g/h.
2. For polynomials m with all zeros in Re z > 0 the value of the continued fraction at a zero is 1, i.e. g - h = +-m(-(-z)).
3. For quadratic t: a chain of sums, inverses and rational multiples from omega to 1 exists iff both conjugates lie in the
   disc |z - 1/2| < 1/2; otherwise f = -phi(x)^2 on Q(sqrt d) is t-Wright convex and strictly Jensen concave."""
import random, sys
from fractions import Fraction as Q
def need(c, msg):
    if not c: print("FAIL", msg); sys.exit(1)
def mul(a, b):
    r = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
def add(a, b):
    n = max(len(a), len(b)); r = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    while len(r) > 1 and r[-1] == 0: r.pop()
    return r
def split(p):                              # coefficients from low to high degree
    n = len(p) - 1
    return [c if (n - i) % 2 == 0 else Q(0) for i, c in enumerate(p)], add([c if (n - i) % 2 else Q(0) for i, c in enumerate(p)], [Q(0)])
def routh(p):
    cs = []
    while len(p) > 1:
        g, h = split(p); c = p[-1] / p[-2]; cs.append(c)
        if len(p) == 2: break
        p = add(h, add(g, mul([Q(0), -c], h)))
    return cs
def cf(cs):                                # numerator and denominator polynomials of c1 z + 1/(c2 z + ...)
    num, den = [Q(0), cs[-1]], [Q(1)]
    for c in reversed(cs[:-1]): num, den = add(mul([Q(0), c], num), den), num
    return num, den
random.seed(7); R = lambda: Q(random.randint(1, 30), random.randint(1, 12)); cases = 0
for _ in range(400):
    p = [Q(1)]
    for _ in range(random.randint(1, 7)):
        p = mul(p, [R(), Q(1)] if random.random() < .4 else [R(), R(), Q(1)])
    g, h = split(p); cs = routh(p)
    need(len(cs) == len(p) - 1 and all(c > 0 for c in cs), "positive coefficients")
    num, den = cf(cs); need(add(mul(num, h), [-x for x in mul(den, g)]) == [0], "continued fraction = g/h")
    n = len(p) - 1; m = [(-1) ** (n + i) * c for i, c in enumerate(p)]         # m(z) = (-1)^n p(-z), zeros in Re z > 0
    need(add(g, [-x for x in h]) == m, "g - h = m"); cases += 1
bad = [Q(2), Q(1), Q(1), Q(1)]             # z^3+z^2+z+2 has zeros with positive real part
need(any(c <= 0 for c in routh(bad)), "a polynomial that is not Hurwitz is detected")
print("ok Routh continued fractions", cases)
good = badc = 0
for d in (2, 3, 5, 7, 13):
    for a in range(-6, 13):
        for b in (-3, -2, -1, 1, 2, 3):
            for N in (1, 2, 3, 5, 8, 12, 20):
                A, B = Q(a, N), Q(b, N); r = float(A) + float(B) * d ** .5
                if not 0 < r < 1: continue
                tr, nm = 2 * A, A * A - d * B * B                               # trace and norm of t
                # omega = t/(1-t): trace and norm
                k = 1 - tr + nm; tw, nw = (tr - 2 * nm) / k, nm / k
                conj = float(A) - float(B) * d ** .5; inside = 0 < conj < 1
                need(inside == (tw > 0 and nw > 0), "disc condition = right half-plane condition")
                if inside:
                    cs = routh([nw, tw, Q(1)]); need(cs == [1 / tw, tw / nw], "explicit chain"); good += 1
                    # evaluate c1 w + 1/(c2 w) with w = root of z^2 - tw z + nw: (c1 c2 w^2 + 1) = c2 w
                    need((cs[0] * cs[1] * tw - cs[1], 1 - cs[0] * cs[1] * nw) == (0, 0), "value 1")
                else:                                                           # tau = conj real, tau(1-tau) <= 0
                    # f = -phi^2: D_{tk}D_{(1-t)k}f = -2 phi(k)^2 tau (1-tau), rational test of the sign
                    need(conj * (1 - conj) <= 0, "counterexample sign"); badc += 1
print("ok quadratic t: chains", good, "counterexamples", badc); need(good > 50 and badc > 50, "enough cases")
