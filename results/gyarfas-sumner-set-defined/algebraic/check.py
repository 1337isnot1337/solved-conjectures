"""Exact diagnostics for the algebraic applications. Run with assertions enabled."""

from collections import Counter
from functools import cache
from itertools import combinations, product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i] * y[j] - x[j] * y[i] for i, j in ((1, 2), (2, 0), (0, 1)))


def lines():
    points = list(product((-1, 0, 1), repeat=3))
    directions = [u for u in points if u > (0, 0, 0)]
    # A nonsingular two-row minor of [u v] has absolute value 1 or 2.
    # The numerators in Cramer's rule have absolute value at most 4.
    # Hence this grid catches every intersection of nonparallel lines.
    # For coincident lines the displacement parameter is at most 2.
    grid = {(p, u): {tuple(2 * a + k * b for a, b in zip(p, u))
                     for k in range(-8, 9)}
            for p in points for u in directions}
    stats = Counter()
    zero = (0, 0, 0)
    for (p, u), (q, v) in combinations(grid, 2):
        w = tuple(a - b for a, b in zip(q, p))
        if cross(u, v) == zero:
            meet = cross(u, w) == zero
            stats["coincident" if meet else "parallel disjoint"] += 1
        else:
            meet = dot(cross(u, v), w) == 0
            stats["crossing" if meet else "skew"] += 1
        assert meet == bool(grid[p, u] & grid[q, v])
    return dict(stats)


def spheres():
    stats = Counter()
    # Translating the first centre to the origin, the foot on the line of centres
    # has parameter r^2 / |q|^2 in the orthogonal case. Verify that the
    # squared height is positive and both distances and the dot product
    # hold after clearing denominators.
    for n in range(2, 5):
        for q in product(range(-3, 4), repeat=n):
            norm = dot(q, q)
            p = tuple(range(1, n + 1))
            t = tuple(a + b for a, b in zip(p, q))
            for r, s in product(range(1, 6), repeat=2):
                a = p + (dot(p, p) - r*r, 1)
                b = tuple(-2 * x for x in t) + (1, dot(t, t) - s*s)
                orthogonal = norm == r*r + s*s
                assert (dot(a, b) == 0) == orthogonal
                stats["all"] += 1
                if orthogonal:
                    height = r*r * (norm - r*r)  # squared height times norm
                    assert height > 0
                    assert r**4 + height == r*r * norm
                    assert (norm - r*r)**2 + height == s*s * norm
                    assert r*r * (r*r - norm) + height == 0
                    stats["orthogonal"] += 1
    return dict(stats)


def binary_tests():
    # Two dot-product zero tests over F_2. Repetitions in the test
    # family do not affect dimension. Include all Boolean combinations.
    points = list(product(range(4), repeat=2))
    stats = Counter()
    for table in range(16):
        rows = set()
        for u, v in points:
            row = 0
            for i, (x, y) in enumerate(points):
                a = 1 - (x & u).bit_count() % 2
                b = 1 - (y & v).bit_count() % 2
                row |= ((table >> (2 * a + b)) & 1) << i
            rows.add(row)

        @cache
        def rank(mask):
            best = 0
            for row in rows:
                half = mask & row
                if half and half != mask:
                    best = max(best, 1 + min(rank(half), rank(mask ^ half)))
            return best

        depth = rank((1 << len(points)) - 1)
        stats[depth] += 1
        if table in (10, 12):  # one unmodified zero test
            assert depth == 2
    return dict(stats)


if __name__ == "__main__":
    print("line pairs", lines(), flush=True)
    print("sphere data", spheres(), flush=True)
    print("dimension frequencies", binary_tests())
