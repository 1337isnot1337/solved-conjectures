"""Optional checks for PROOF.md. The proof does not depend on this file.

Part 1 (exact rational arithmetic): the six-point sets X_u, the bound on
translates that contain the centre, and the boundary-length bound.
Part 2 (floating point): the numbers in the estimate for the ball.
Runs in a few seconds with the Python standard library.
"""
from fractions import Fraction as F
import math
import random

random.seed(1)
ONE = F(1)


def a(i, u, s):
    p = [None] * 3
    p[i], p[(i + 1) % 3], p[(i + 2) % 3] = -1 - s, u, 1 + s - u
    return p


def b(i, u, s):
    p = [None] * 3
    p[i], p[(i - 1) % 3], p[(i + 1) % 3] = 1 - s, u - 1, s - u
    return p


def inside(p, c, lam, s):
    return all(c[j] - lam * (1 + s) <= p[j] <= c[j] + lam * (1 - s) for j in range(3))


def rnd(lo, hi, n=5040):
    return lo + (hi - lo) * F(random.randrange(n + 1), n)


def edge_len(kind, i, c, lam, s):
    """length of (c + lam K_s) on the edge A_i or B_i, measured by a coordinate"""
    fixed = -1 - s if kind == "A" else 1 - s
    if not c[i] - lam * (1 + s) <= fixed <= c[i] + lam * (1 - s):
        return F(0)
    j, k = (i + 1) % 3, (i + 2) % 3
    lo, hi = (2 * s, 1 - s) if kind == "A" else (-1 - s, 2 * s)
    lo = max(lo, c[j] - lam * (1 + s), -fixed - c[k] - lam * (1 - s))
    hi = min(hi, c[j] + lam * (1 - s), -fixed - c[k] + lam * (1 + s))
    return max(F(0), hi - lo)


def part1():
    for s in (F(1, 22), F(1, 30), F(1, 100), F(1, 1000)):
        half = F(1, 2)
        for _ in range(300):
            u = rnd(2 * s, 1 - s)
            X = [a(i, u, s) for i in range(3)] + [b(i, u, s) for i in range(3)]
            for p in X:
                assert sum(p) == 0 and all(-1 - s <= x <= 1 - s for x in p)
            for m in range(6):
                for n in range(m):
                    gap = max(abs(x - y) for x, y in zip(X[m], X[n]))
                    assert gap >= 1
        best = F(0)
        for _ in range(6000):
            c0, c1 = rnd(-ONE, ONE), rnd(-ONE, ONE)
            c = [c0, c1, -c0 - c1]
            u = rnd(2 * s, 1 - s, 1000003)
            X = [a(i, u, s) for i in range(3)] + [b(i, u, s) for i in range(3)]
            assert sum(inside(p, c, half, s) for p in X) <= 1
            if inside([0, 0, 0], c, half, s):
                assert all(edge_len("A", i, c, half, s) == 0 for i in range(3))
                best = max(best, max(edge_len("B", i, c, half, s) for i in range(3)))
        assert best <= half + F(5, 2) * s < 1 - 3 * s
        top = F(0)
        for _ in range(6000):
            lam = rnd(F(1, 10), F(3, 7))
            c0, c1 = rnd(-ONE, ONE), rnd(-ONE, ONE)
            c = [c0, c1, -c0 - c1]
            tot = sum(edge_len(k, i, c, lam, s) for k in "AB" for i in range(3))
            assert tot <= 2 * lam
            top = max(top, tot / (2 * lam))
        print("s =", s, "centre copy covers at most", float(best), "of", float(1 - 3 * s),
              "; best boundary ratio seen", round(float(top), 4))
    # six half-size copies at the vertices cover the regular hexagon
    V = [(1, -1, 0), (1, 0, -1), (0, 1, -1), (-1, 1, 0), (-1, 0, 1), (0, -1, 1)]
    n = 60
    for x in range(-n, n + 1):
        for y in range(-n, n + 1):
            z = -x - y
            if abs(z) <= n:
                assert any(all(abs(2 * p - n * q) <= n for p, q in zip((x, y, z), v)) for v in V)
    assert F(3) / (F(3, 7) * F(4, 7)) == F(49, 4) == F(7) / F(4, 7)
    print("hexagon part: all assertions hold")


def part2():
    def upper(d):
        return 4 + 1.576 * 2 ** d * math.sqrt(2 * math.pi * (d + 1)) * (1 + (d - 1) * math.log(2 * d - 1))

    assert math.exp(0.4548) < 1.576
    for d in range(26, 400):
        e = math.pi / (12 * d)
        assert (d - 1) * -math.log(2 * math.sin(math.pi / 6 - e)) < 0.4548
        assert upper(d) < 4 * 7 ** ((d - 1) / 2)
    for d in (25, 26, 27, 28, 40, 100):
        print("d =", d, "ball bound / product bound = %.4g" % (upper(d) / (4 * 7 ** ((d - 1) / 2))))
    for k in range(1, 2001):
        lam = k / 4000
        assert (1 + 3 / lam) ** 2 >= 98 * (1 - lam) - 1e-9
        assert math.asin(lam) <= math.pi * lam / 3 + 1e-12


part1()
part2()
print("done")
