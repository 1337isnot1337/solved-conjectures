"""Rational margins and small moment-curve incidence checks for Erdős 813."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def log_bounds(x):
    """Enclose -log(x) for 0 < x < 1 by bounding the positive series tail."""
    y = 1 - x
    assert 0 < y < 1
    lower = sum(y**j / j for j in range(1, 13))
    return lower, lower + y**13 / (13*x)


def margins():
    a, b, c = Q(49, 100), Q(116, 10000), Q(12, 1000)
    assert 4 - 12*a < 0 and 16*(3 - 6*a) < 2 + 2*a
    assert 2 + 2*a < Q(1727, 1000)**2
    assert (Q(1727, 1000) + Q(4, 2000))**2 < Q(299, 100)
    assert log_bounds(1 - a*a)[1] / 24 < b
    assert log_bounds(Q(299, 400))[0] / 24 > c
    assert sum(Q(9**i, factorial(i)) for i in range(16)) > 4001
    assert Q(9, 12) < 1 - c
    d = Q(5118, 10000)
    assert (d + 1 - b) / 3 == Q(1, 2) + Q(1, 15000)
    assert (d + 1 - c) / 3 == Q(1, 2) - Q(1, 15000)
    assert d - b - Q(1, 4) > 0


def plane_check(q):
    points = list(product(range(q), repeat=3))
    lines = []
    on = {v: set() for v in points}
    neighbors = {v: set() for v in points}
    for u, y, z in points:
        line = {(x, (y + x*u) % q, (z + x*u*u) % q) for x in range(q)}
        for v in line:
            other = line - {v}
            assert not neighbors[v] & other
            neighbors[v].update(other)
            on[v].add(len(lines))
        lines.append(line)
    assert all(len(on[v]) == q for v in points)
    for v in points:
        for a, b in combinations(neighbors[v], 2):
            if a in neighbors[b]:
                assert on[v] & on[a] & on[b]
        assert all(x != v[0] for x, _, _ in neighbors[v])
    if q == 2:
        for t in range(len(points) + 1):
            for subset in combinations(points, t):
                occupancies = Counter(i for v in subset for i in on[v])
                assert sum(occupancies.values()) == q*t
                assert sum(j-1 for j in occupancies.values()) >= q*(t-q*q)
                if all(j <= 1 for j in occupancies.values()):
                    assert t <= q*q


if __name__ == "__main__":
    margins()
    for prime in (2, 3, 5, 7):
        plane_check(prime)
    print("Rational margins, four incidence systems and 256 subsets passed.")
