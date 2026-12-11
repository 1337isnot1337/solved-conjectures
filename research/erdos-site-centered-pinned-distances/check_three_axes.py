"""Finite checks of simultaneous bisector counts and the two-reflection example."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd


def axis(y, z):
    # Perpendicular bisector A x + B y = C, primitive with canonical sign.
    a, b = (2 * (t - s) for s, t in zip(y, z))
    c = sum(t * t - s * s for s, t in zip(y, z))
    g = gcd(a, b, c)
    if a < 0 or (a == 0 and b < 0):
        g = -g
    return a // g, b // g, c // g


def radial(x, y):
    a, b = (t - s for s, t in zip(x, y))
    g = gcd(a, b)
    if a < 0 or (a == 0 and b < 0):
        g = -g
    return a // g, b // g


def check(points, wanted=()):
    n = len(points)
    weights = Counter(axis(y, z) for y, z in combinations(points, 2))
    found = set()
    for x in points:
        circles = defaultdict(list)
        loads = Counter()
        for y in points - {x}:
            circles[sum((a - b) ** 2 for a, b in zip(x, y))].append(y)
            loads[radial(x, y)] += 1
        if max(map(len, circles.values()), default=0) > 3:
            return False
        local = Counter()
        patterns = defaultdict(list)
        for row in circles.values():
            axes = frozenset(axis(y, z) for y, z in combinations(row, 2))
            local.update(axes)
            if len(row) == 3:
                assert len(axes) == 3
                found.add((x, frozenset(row)))
                patterns[axes].append(frozenset(radial(x, y) for y in row))
        assert sum(local.values()) <= n - 1
        assert all(weights[line] == u for line, u in local.items())
        for axes, rays in patterns.items():
            assert len(set(rays)) == 1 and len(rays[0]) >= 2
            assert len(rays) <= min(loads[ray] for ray in rays[0])
            assert all(a*x[0] + b*x[1] == c for a, b, c in axes)
    for x, y, z, w, m in wanted:
        assert (x, frozenset((y, z, w))) in found
        for pair in [(y, z), (y, w)]:
            assert weights[axis(*pair)] >= m*m
        a, b, c = axis(z, w)
        assert weights[a, b, c] == 1
        assert sum(a*p + b*q == c for p, q in points) == 1
    return True


def examples(m):
    # u = (1,0), v = (B,C). Multiply all coordinates by 2 C |v|^2.
    b, c = 113, 197
    q = b*b + c*c
    scale = 2*c*q
    indices = range(1, m+1)
    differences = range(1-m, m)

    def grid(i, j):
        return 8701439 + i + b*j, 3888317 + c*j

    def second(i, j):
        h, k = grid(i, j)
        t = 4*c*(h*b + k*c)
        return scale*h - b*t, scale*k - c*t

    pins = {(a, d): (c*q*a, q*(q*d - b*a)) for a, d in product(indices, repeat=2)}
    bases = {(i, j): tuple(scale*t for t in grid(i, j)) for i, j in product(indices, repeat=2)}
    left = {(i, j): (-scale*h, scale*k) for i, j in product(differences, indices)
            for h, k in [grid(i, j)]}
    right = {(i, j): second(i, j) for i, j in product(indices, differences)}
    points = set().union(*(g.values() for g in (pins, bases, left, right)))
    assert len(points) == 6*m*m - 2*m
    wanted = [(x, y, left[i-a, j], right[i, j-d], m)
              for (a, d), x in pins.items() for (i, j), y in bases.items()]
    assert len({(x, frozenset((y, z, w))) for x, y, z, w, _ in wanted}) == m**4
    assert check(points, wanted)
    for group in [set(left.values()), set(right.values()), set(bases.values())]:
        for pin in group:
            assert len({sum((a - b)**2 for a, b in zip(pin, p))
                        for p in points - group}) == len(points - group)
    return len(points), len(wanted)


if __name__ == "__main__":
    lattice = list(product(range(3), repeat=2))
    print("locally capped subsets:", sum(check(set(s)) for k in range(10)
                                           for s in combinations(lattice, k)))
    # Two different radii with the same three axes at the origin.
    assert check({(0, 0), (1, 0), (-1, 0), (0, 1), (3, 0), (-3, 0), (0, 3)})
    for m in range(2, 10):
        print("m, sites, two-reflection triples:", m, *examples(m))
