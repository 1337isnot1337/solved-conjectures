"""Exact examples for the graph theorem and the affine power inequality.

This checks finite instances. The general arguments are in the written proofs.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def psd(a):
    """Symmetric elimination including zero pivots."""
    while a:
        h, *v = a[0]
        if h < 0 or h == 0 and any(v):
            return False
        a = [[z - (x * y / h if h else 0) for z, y in zip(row[1:], v)]
             for row, x in zip(a[1:], v)]
    return True


def graph(n, edges, w, t):
    m = len(edges)
    assert len(w) == len(t) == m and min(w) > 0 and min(t) > 0 and sum(t) <= 1

    # In the phase construction use half the given masses to get a strict margin.
    p = [(1 - sum(t) / 2) / n for _ in range(n)]
    for (u, v), h in zip(edges, t):
        p[u] += h / 4
        p[v] += h / 4
    assert sum(p) == 1
    for x in product((0, 1), repeat=n-1):
        if any(x):
            y = (0,) + x
            cut = sum(h for (u, v), h in zip(edges, t) if y[u] != y[v])
            charge = sum(a * b for a, b in zip(p, y))
            assert min(charge, 1 - charge) > cut / 4

    # A disconnected choice necessarily fails domination of the connected graph.
    inc = [[int(i == u) - int(i == v) for i in range(1, n)] for u, v in edges]
    successes = 0
    for tree in combinations(range(m), n-1):
        c = [(int(i in tree) - t[i]) * w[i] for i in range(m)]
        gap = [[sum(h * e[i] * e[j] for h, e in zip(c, inc))
                for j in range(n-1)] for i in range(n-1)]
        successes += psd(gap)
    assert successes
    print(f"{n} vertices, {m} edges, {successes} successful trees")
    return successes


def powers(d, e):
    # Monic polynomials evaluated at distinct nodes, with Lagrange duals.
    m = d + e + 1
    x = [i * i + i - 7 for i in range(m)]
    w = [[prod(a - x[j] for j in s) for a in x]
         for s in combinations(range(m), d)]
    z = [[Q(1, prod(x[i] - x[j] for j in s if i != j)) if i in s else 0
          for i in range(m)] for s in combinations(range(m), d+1)]
    for v in z:
        for k in range(d+1):
            assert sum(c * a**k for c, a in zip(v, x)) == int(k == d)
    p = list(range(1, m+1))
    q = [i*i + 2 for i in reversed(p)]
    for h in (2, 3):
        a = min(sum(c * abs(y)**h for y, c in zip(v, p)) for v in w)
        b = min(sum(c * abs(y)**h for y, c in zip(v, q)) for v in z)
        assert 0 < a * b < sum(i * j for i, j in zip(p, q))
    print(f"Affine dimensions {d}, {e}, powers 2 and 3 passed")


def main():
    cycle = [(i, (i+1) % 7) for i in range(7)]
    assert graph(7, cycle, [1]*7, [Q(1, 7)]*7) == 7
    for n, edges in ((4, list(combinations(range(4), 2))),
                     (6, list(product(range(3), range(3, 6)))),
                     (4, [(0, 1), (0, 1), (1, 2), (2, 0), (2, 3)])):
        m = len(edges)
        graph(n, edges, [Q(i*i + 3, i + 2) for i in range(m)],
              [Q(2*i, m*(m+1)) for i in range(1, m+1)])
    assert 80**2 * 6 < 196**2  # 6 (7 + 2 sqrt(6)) / (7 - 2 sqrt(6)) < 34
    powers(3, 3)
    powers(4, 4)


if __name__ == "__main__":
    main()
