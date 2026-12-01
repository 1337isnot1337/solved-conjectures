#!/usr/bin/env python3
"""Exact one-point extension checks in the metric diag(3,1)."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

PALASTI = [(0, 2), (2, 0), (4, 0), (5, 5), (3, 9), (1, 7), (3, 7), (2, 4)]


def dist(p, q):
    return 3*(p[0]-q[0])**2 + (p[1]-q[1])**2


def path(a):
    seen = set()
    j = 0
    while j < len(a):
        if not 1 <= a[j] <= 3:
            return False
        seen.add(j)
        j += a[j]
    return j == len(a) and all(not c or i in seen for i, c in enumerate(a))


def check_compositions():
    for n in range(1, 10):
        for a in product(range(4), repeat=n):
            assert path(a) == (sorted(j+c for j, c in enumerate(a)) == list(range(1, n+1)))


def candidates(points):
    n = len(points)
    counts = Counter(dist(p, q) for p, q in combinations(points, 2))
    d = sorted(counts, key=counts.get)
    assert [counts[x] for x in d] == list(range(1,n))
    anchor_count = min(6, n)
    assert anchor_count == 6
    cand = set()
    for p, q, r in combinations(points[:anchor_count], 3):
        a,b = 6*(q[0]-p[0]), 2*(q[1]-p[1])
        c,e = 6*(r[0]-p[0]), 2*(r[1]-p[1])
        det = a*e-b*c
        assert det
        f,g = dist(q, (0,0))-dist(p, (0,0)), dist(r, (0,0))-dist(p, (0,0))
        for s,t,u in product(d, repeat=3):
            h,k = f+s-t,g+s-u
            x = (Q(e*h-b*k, det), Q(a*k-c*h, det))
            if x not in points and dist(x,p) == s:
                cand.add(x)
    return d, cand


def check_palasti():
    d, cand = candidates(PALASTI)
    near = 0
    exact = []
    for x in cand:
        inc = Counter(dist(x,p) for p in PALASTI)
        new = inc.keys()-set(d)
        near += sum(inc[a] for a in d) >= len(PALASTI)-3
        if len(new) != 1 or max(inc.values()) > 3:
            continue
        a = [inc[next(iter(new))]] + [inc[z] for z in d]
        if path(a):
            exact.append(x)
    assert not exact
    print(f"Palasti: {len(cand)} rational candidates, {near} with at least n-3 old matches, {len(exact)} pass the histogram plus radial cap")


if __name__ == '__main__':
    check_compositions()
    print("349524 increment vectors checked exactly")
    check_palasti()
