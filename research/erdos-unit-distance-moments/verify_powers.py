"""Finite checks for POWERS.md using only Python 3.

Check the forest-plus-two rank bound, including a dependent graph
with three cycles. These examples do not prove the limiting estimates.
"""

from itertools import combinations
from math import gcd, isqrt


def row(points, edge):
    # Half the gradient. In oblique lattice coordinates a common invertible
    # change of the two columns per vertex preserves rank.
    a, b = edge
    v = [0] * (2 * len(points))
    for j in range(2):
        v[2*a+j] = points[a][j] - points[b][j]
        v[2*b+j] = -v[2*a+j]
    return v


def rank(rows):
    """Exact row reduction over Q by integer operations."""
    basis = {}
    for v in rows:
        while any(v):
            j = next(i for i, x in enumerate(v) if x)
            if j not in basis:
                basis[j] = v
                break
            u = basis[j]
            v = [u[j]*x - v[j]*y for x, y in zip(v, u)]
            g = gcd(*v)
            if g:
                v = [x // g for x in v]
    return len(basis)


def components(n, edges):
    ids = list(range(n))
    for a, b in edges:
        ids = [ids[a] if x == ids[b] else x for x in ids]
    return len(set(ids))


def wheel():
    points = [(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    edges = []
    for a, b in combinations(range(len(points)), 2):
        x, y = (points[a][j] - points[b][j] for j in (0, 1))
        if x*x + x*y + y*y == 1:
            edges.append((a, b))
    assert len(edges) == 12
    n = len(points)
    rows = {e: row(points, e) for e in edges}
    independent = 0
    for m in range(len(edges)+1):
        for subset in combinations(edges, m):
            r = rank(rows[e] for e in subset)
            assert r >= min(m, n - components(n, subset) + 2)
            independent += r == m
    assert independent == 4095
    print("Wheel:", 1 << len(edges), "subsets,", independent, "independent")


def rectangle():
    # Scale unit lengths to 5. Join all corner pairs by straight chains,
    # subdividing the two diagonals as well. Their crossing is not a vertex.
    points = [(0, 0), (15, 0), (15, 20), (0, 20)]
    edges = []
    for a, b in combinations(range(4), 2):
        dx, dy = (points[b][j] - points[a][j] for j in (0, 1))
        size = isqrt(dx*dx + dy*dy) // 5
        assert dx % size == dy % size == 0
        prev = a
        for i in range(1, size):
            p = (points[a][0] + i*(dx//size), points[a][1] + i*(dy//size))
            assert p not in points
            edges.append((prev, len(points)))
            prev = len(points)
            points.append(p)
        edges.append((prev, b))
    n, m = len(points), len(edges)
    assert (n, m, components(n, edges)) == (22, 24, 1)
    rows = [row(points, e) for e in edges]
    assert all(sum(x*x for x in v) == 50 for v in rows)
    assert rank(rows) == n+1 == m-1
    for i in range(m):
        assert rank(rows[:i] + rows[i+1:]) == m-1
    print("Subdivided rectangle:", n, "points,", m, "edges, rank", m-1)


def integer_bounds():
    cases = 0
    for n in range(2, 81):
        # Use the weakest count 2n-3. For larger counts the LHS increases.
        f = 2*n-3
        for d in range(f+1):
            for c in range(1, min(n, d+1)+1):
                r = min(f-d, n-c+2)
                assert 2*d + r >= min(f, n+1)
                assert 2*n - 1 - 2*d - r <= 2 * max(1, (n-1)//2)
                cases += 1
    print("Finite bound:", cases, "triples")


if __name__ == "__main__":
    wheel()
    rectangle()
    integer_bounds()
