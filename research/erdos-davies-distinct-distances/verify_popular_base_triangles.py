"""Exact checks of the orientation split and fixed-base triangle energy."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from random import Random


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x, y):
    return x[0]-y[0], x[1]-y[1]


def conj(x):
    return x[0], -x[1]


def mul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def norm(x):
    return x[0]**2+x[1]**2


def isometry(p, q, u, v, rev):
    if rev:
        p, q = conj(p), conj(q)
    delta = minus(q, p)
    a = mul(minus(v, u), conj(delta))
    a = F(a[0], norm(delta)), F(a[1], norm(delta))
    return rev, a, minus(u, mul(a, p))


def image(g, p):
    rev, a, b = g
    return add(mul(a, conj(p) if rev else p), b)


def verify(pts):
    rows = {}
    for p, q in permutations(pts, 2):
        rows.setdefault(norm(minus(p, q)), []).append((p, q))
    q_energy = sum(len(edges)**2 for edges in rows.values())
    motions = {False: set(), True: set()}
    for r, edges in rows.items():
        direct, reverse = Counter(), Counter()
        for p, q in edges:
            for u, v in edges:
                for rev, count in ((False, direct), (True, reverse)):
                    g = isometry(p, q, u, v, rev)
                    count[g] += 1
                    motions[rev].add(g)
        assert sum(reverse.values()) == sum(direct.values()) == len(edges)**2
        e1, e2 = (sum(z*z for z in count.values()) for count in (direct, reverse))
        assert e2 <= e1
        triangles = Counter((norm(minus(p, x)), norm(minus(q, x)))
                            for p, q in edges for x in pts if x not in (p, q))
        t = sum(z*z for z in triangles.values())
        upper = sum(k*(sum(image(g, p) in pts for p in pts)-2)
                    for count in (direct, reverse) for g, k in count.items())
        assert t <= upper
        assert t*t <= (e1+e2)*2*q_energy
    for rev in motions:
        weight = 0
        for g in motions[rev]:
            m = sum(image(g, p) in pts for p in pts)
            weight += m*(m-1)
        assert weight == q_energy
    return len(rows)


def main():
    rng = Random(657)
    pts = [{(0, 0), (1, 0), (3, 0), (8, 0)},
           {(0, 0), (0, 1), (2, 0), (2, 1)}]
    for _ in range(60):
        pts.append(set(rng.sample([(x, y) for x in range(5) for y in range(6)], 7)))
    checks = sum(verify(case) for case in pts)
    print(f"{checks} fixed-base inventories across {len(pts)} point sets passed")


if __name__ == "__main__":
    main()
