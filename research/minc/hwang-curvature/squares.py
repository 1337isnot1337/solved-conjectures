"""Verify the symmetrized order-specific identities using integer arithmetic."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, factorial
from pathlib import Path
import json
import sys


def check(n):
    raw = json.loads(Path(__file__).with_name(f"order{n}.json").read_text())
    den = raw["denominator"]
    squares = raw["squares"]
    assert raw["order"] == n and isinstance(den, int) and den > 0
    assert squares[0][1:] == [[], [[1, 0]]]
    assert squares[0][0] * {5: 200, 6: 12000}[n] > den
    poly = Counter()
    for weight, factors, terms in squares:
        assert isinstance(weight, int) and weight > 0
        # First square the indicated integer polynomial. A variable with
        # number j belongs to row j // n and column j % n.
        square = Counter()
        for i, (x, *m) in enumerate(terms):
            assert isinstance(x, int) and 1 <= len(m) <= 2
            for y, *q in terms[:i]:
                square[tuple(sorted(m + q))] += 2*x*y
            square[tuple(sorted(m + m))] += x*x
        for cell in factors:
            for monomial, a in tuple(square.items()):
                square[tuple(sorted((*monomial, cell)))] += a
        for key, a in square.items():
            assert all(type(j) is int and 0 <= j < n*n for j in key)
            poly[key] -= a*weight

    # Compare to P''(1/2)/(n(n-1)), averaged over permutations.
    two = 2**(n-2)
    poly = Counter({k: v*two for k, v in poly.items() if v})
    for k in range(2, n+1):
        diagonal = tuple(i*(n+1) for i in range(k))
        poly[diagonal] += den*comb(n-2, k-2)*2**(n-k)

    # The rest works with unnormalized sums over injections. A global
    # factor (n!)^2 removes the denominators. All expressions are averaged
    # with their transpose; permutation of the vertices is immaterial.
    def relabel(edges):
        xs = {}
        ys = {}
        return tuple(sorted((xs.setdefault(i, len(xs)), ys.setdefault(j, len(ys)))
                            for i, j in edges))

    todo = Counter()
    for monomial, coef in poly.items():
        if coef:
            edges = relabel(divmod(j, n) for j in monomial)
            p = len({i for i, _ in edges})
            q = len({j for _, j in edges})
            todo[edges] += coef*factorial(n-p)*factorial(n-q)

    # Canonical form at terminal graphs only. Fix a row order, then sort
    # the lists of neighbors of all columns, with multiplicities.
    def label(edges):
        rows = sorted({i for i, _ in edges})
        cols = sorted({j for _, j in edges})
        adj = [[i for i, j in edges if j == col] for col in cols]
        return min(tuple(sorted(tuple(sorted(p[i] for i in col)) for col in adj))
                   for p in permutations(rows))

    @lru_cache(None)
    def reduce_sum(edges):
        flipped = tuple((j,i) for i,j in edges)
        for graph in (edges, flipped):
            rows = Counter(i for i, _ in graph)
            for u, v in graph:
                if rows[u] == 1:
                    rest = list(graph)
                    rest.remove((u,v))
                    result = Counter()
                    for i in rows:
                        if i != u:
                            child = relabel([*rest, (i,v)])
                            result.subtract(reduce_sum(child))
                    return result
        return Counter({min(label(edges), label(flipped)): 1})

    difference = Counter()
    for graph, coef in todo.items():
        if coef:
            for key, a in reduce_sum(graph).items():
                difference[key] += a*coef
    assert all(x == 0 for x in difference.values()), difference
    print(f"Order {n}: {len(squares)} positive weights, {len(difference)} "
          "terminal classes, zero residual.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for order in map(int, sys.argv[1:] or [5, 6]):
        check(order)
