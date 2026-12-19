"""Exact small checks for the log-Hessian deletion step. Standard library only."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def g(k):
    return F(k - 1, k) ** (k - 1)


def permanent(a):
    terms = {0: 1}
    for row in a:
        new = Counter()
        for mask, v in terms.items():
            for k, x in enumerate(row):
                if not (mask >> k) & 1:
                    new[mask | (1 << k)] += x * v
        terms = new
    return terms[(1 << len(a)) - 1]


def check(n, shifts):
    d = len(shifts)
    rows = [tuple((i + h) % n for h in shifts) for i in range(n)]
    cols = range(n)
    gram = [[F(sum(i in r and k in r for r in rows), d**2)
             for k in cols] for i in cols]
    lhs = 1
    # Count independent row choices with exactly one occurrence of j.
    for j in cols:
        kept = [i for i in cols if i != j]
        counts = Counter()
        for chosen, row in enumerate(rows):
            if j not in row:
                continue
            other = [tuple(i for i in r if i != j)
                     for h, r in enumerate(rows) if h != chosen]
            for a in product(*other):
                counts[tuple(a.count(i) for i in kept)] += 1
        mass = sum(counts.values())
        assert F(mass, d**n) == g(d)
        for u in range(n - 1):
            assert sum(m * x[u] for x, m in counts.items()) == mass
        child = [[1 + (u == v) - F(sum(m * x[u] * x[v]
                                       for x, m in counts.items()), mass)
                  for v in range(n - 1)] for u in range(n - 1)]
        for u, i in enumerate(kept):
            for v, k in enumerate(kept):
                triple = sum(j in r and i in r and k in r for r in rows)
                expected = gram[i][k] + (gram[i][j] * gram[k][j] -
                                          F(triple, d**4)) / F(d - 1, d)**2
                assert child[u][v] == expected
        lhs *= g(d)**2 * permanent(child)
    assert lhs >= (g(d) * (1 - F(1, (d - 1)**2)) * permanent(gram))**n


if __name__ == "__main__":
    for d in range(4, 12):
        assert g(d) * (1 - F(1, (d - 1)**2)) >= F(3, 8) > g(27)
    cases = children = 0
    for n in range(3, 8):
        for d in range(3, min(n, 5) + 1):
            for rest in combinations(range(1, n), d - 1):
                check(n, (0,) + rest)
                cases += 1
                children += n
    print(f"8 numerical comparisons, {cases} cyclic cases, {children} deletions")
