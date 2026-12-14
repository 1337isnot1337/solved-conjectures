"""Exact first-round checks for TRIANGLE-STABILITY.md, Section 1."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial, lcm


def fixture(n):
    """A triangle and either a three-vertex path or a four-cycle."""
    adj = [set() for _ in range(n)]
    edges = [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5)]
    if n == 7:
        edges.extend([(5, 6), (6, 3)])
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def verify(n):
    adj = fixture(n)
    vertices = range(n)
    cells = list(product(vertices, repeat=2))
    cap = max(map(len, adj))
    assert cap == 2
    t = [Q(sum(len(adj[y] & row) for y in row), cap**2) for row in adj]
    f = [v - sum(t) / n for v in t]
    assert min(f) < 0 < max(f)
    gamma = Q(1, 100)
    bias = Q(1, 10**6)
    rate = {(y, v): gamma - bias * f[y] * f[v] for y, v in cells}
    for i in vertices:
        assert sum(rate[i, j] for j in vertices) == n * gamma
        assert sum(rate[j, i] for j in vertices) == n * gamma

    # Count clean placements directly and compare to the hypergeometric law.
    clean_counts = Counter()
    trials = []
    for pi in permutations(vertices):
        clean = [(y, v) for y, v in enumerate(pi)
                 if all(pi[z] not in adj[v] for z in adj[y])]
        clean_counts.update(clean)
        trials.append(clean)
    flag = {}
    for y, v in cells:
        q = Q(clean_counts[y, v], factorial(n - 1))
        assert q == Q(comb(n - 1 - len(adj[v]), len(adj[y])), comb(n - 1, len(adj[y])))
        flag[y, v] = rate[y, v] / q
        assert 0 < flag[y, v] < 1

    # Given a permutation, a cell sees at most two independent clean flags.
    # Integrate out the flags exactly in units of 1/den**2.
    den = lcm(*(p.denominator for p in flag.values()))
    weights = {cell: int(den * p) for cell, p in flag.items()}
    raw, occupied = Counter(), Counter()
    for clean in trials:
        first = {}
        for y, v in clean:
            w = weights[y, v]
            for cell in product(adj[y], adj[v]):
                raw[cell] += den * w
                occupied[cell] += (den - first.get(cell, 0)) * w
                first[cell] = w

    scale = factorial(n) * den**2
    for x, u in cells:
        k = Q(raw[x, u], scale)
        p = Q(occupied[x, u], scale)
        assert k == sum(rate[y, v] for y in adj[x] for v in adj[u]) / n
        assert p <= k and p < gamma * cap**2 / n
        if x < 3 and u < 3:
            assert p == k < gamma * cap**2 / n
        if x == u == 4:
            assert p < k
    print(f"n={n}: {len(trials)} permutations, {n*n} exact cell checks")


if __name__ == "__main__":
    for order in (6, 7):
        verify(order)
