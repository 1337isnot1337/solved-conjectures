#!/usr/bin/env python3
"""Exact sanity checks for the energy and rotation-center identities."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from random import Random

# Coordinates stand for (sqrt(3)*a/2, b/2). Palasti's published eight points.
PALASTI = [(0, 2), (2, 0), (4, 0), (5, 5), (3, 9), (1, 7), (3, 7), (2, 4)]


def norm(p):
    a, b = p
    return 3 * a * a + b * b


def difference(p, q):
    return p[0] - q[0], p[1] - q[1]


def center(p, q, r, s):
    # The angle maps q-p to s-r. Only nontranslations have centers.
    a, b = difference(q, p)
    x, y = difference(s, r)
    d = norm((a, b))
    c, v = Q(3*a*x + b*y, d), Q(a*y - b*x, d)
    if c == 1 and v == 0:
        return None, (p[0]-r[0], p[1]-r[1])
    # R(a,b)=(c*a-v*b,3*v*a+c*b); solve (I-R) center = r-Rp.
    j, k = r[0] - c*p[0] + v*p[1], r[1] - 3*v*p[0] - c*p[1]
    det = (1-c)**2 + 3*v*v
    u, w = ((1-c)*j - v*k)/det, (3*v*j + (1-c)*k)/det
    return (u, w), (c, v)


def check(points):
    classes = {}
    for p, q in permutations(points, 2):
        classes.setdefault(norm(difference(p, q)), []).append((p, q))
    motion_weights = Counter()
    for segs in classes.values():
        for p, q in segs:
            for r, s in segs:
                motion_weights[center(p, q, r, s)] += 1
    assert sum(motion_weights.values()) == sum(len(v)**2 for v in classes.values())
    center_moments = Counter()
    ps = set(points)
    for (o, angle), weight in motion_weights.items():
        if o is None:
            continue
        c, v = angle
        n = 0
        for p in points:
            a, b = difference(p, o)
            n += (o[0] + c*a - v*b, o[1] + 3*v*a + c*b) in ps
        assert weight == n*(n-1)
        center_moments[o] += n - int(o in ps)
    for o, witnessed in center_moments.items():
        col = Counter(norm(difference(p, o)) for p in points if p != o)
        budget = sum(a*(a-1) for a in col.values())
        assert witnessed <= budget
        if max(col.values()) <= 3:
            assert budget <= 2*len(points)
    return sorted(len(v)//2 for v in classes.values())


if __name__ == "__main__":
    assert check(PALASTI) == list(range(1, 8))
    rng = Random(217)
    grid = list((i, j) for i in range(-3, 4) for j in range(-3, 4))
    for _ in range(120):
        check(rng.sample(grid, rng.randrange(3, 11)))
    print("121 exact energy and centre inventories passed")
