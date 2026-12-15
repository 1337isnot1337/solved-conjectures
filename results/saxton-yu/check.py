"""Exact finite cross-checks for the written characteristic-zero proof."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
from random import Random


def coefficient(columns, a):
    """Ordinary product of column forms, with exponent truncation."""
    terms = Counter({(0,) * len(a): 1})
    for col in columns:
        new = Counter()
        for exp, value in terms.items():
            for i, c in enumerate(col):
                if c and exp[i] < a[i]:
                    e = exp[:i] + (exp[i] + 1,) + exp[i + 1:]
                    new[e] += c * value
        terms = new
    return terms[a]


def squarefree(columns, a):
    """Independently multiply row forms with square-zero variables."""
    terms = Counter({0: 1})
    for row, count in zip(zip(*columns), a):
        for _ in range(count):
            new = Counter()
            for mask, value in terms.items():
                for j, c in enumerate(row):
                    if c and not mask & (1 << j):
                        new[mask | (1 << j)] += c * value
            terms = new
    return terms


def determinant(rows):
    d = len(rows)
    return sum((-1) ** sum(p[i] > p[j] for i in range(d) for j in range(i + 1, d))
               * prod(rows[i][p[i]] for i in range(d)) for p in permutations(range(d)))


def check(columns, a):
    h, n = len(a), len(columns)
    strict = True
    for r in range(1, h + 1):
        for subset in combinations(range(h), r):
            support = sum(any(col[i] for i in subset) for col in columns)
            slack = support - sum(a[i] for i in subset) - r + 1
            if slack < 0:
                return "outside"
            if r < h and not slack:
                strict = False
    values = squarefree(columns, a)
    assert any(values.values())
    scale = prod(map(factorial, a))
    for group in combinations(range(n), sum(a)):
        coeff = coefficient([columns[j] for j in group], a)
        assert values[sum(1 << j for j in group)] == scale * coeff
    if not strict:
        return "split"
    # Test the stronger intermediate assertion from (8) and (9).
    d = h - 1
    assert n == sum(a) + d
    equations = [tuple(int(i == j) for i in range(d)) for j in range(d)]
    equations += [col[:d] for col in columns]
    for wedge in combinations(range(n + d), d):
        if not determinant([equations[i] for i in wedge]):
            continue
        exp = tuple(e + (i < d and i in wedge) for i, e in enumerate(a))
        remaining = [col for j, col in enumerate(columns) if j + d not in wedge]
        if coefficient(remaining, exp):
            return "period"
    raise AssertionError((columns, a))


def covers():
    for n in range(1, 13):
        k = n // 2
        witnesses = set()
        for vertex in product(range(2), repeat=n):
            hits = [i for i in range(k) if vertex[2*i] == vertex[2*i+1]]
            hits += [s for s in range(k, n - k + 1) if sum(vertex) == s]
            assert hits
            if len(hits) == 1:
                witnesses.add(hits[0])
        assert len(witnesses) == (n + 1) // 2 + 1


if __name__ == "__main__":
    types = [col for col in product((-1, 0, 1), repeat=3)
             if next((v for v in col if v), 0) == 1]
    small = Counter(check(cols, (1, 1, 1))
                    for cols in combinations_with_replacement(types, 5))
    rng = Random(1935)
    weighted = Counter()
    for a in [(2, 3), (1, 2, 2), (3, 1, 1), (2, 1, 1, 1)]:
        for _ in range(60):
            cols = [tuple(rng.randrange(-2, 3) for _ in a)
                    for _ in range(sum(a) + len(a) - 1)]
            weighted[check(cols, a)] += 1
    covers()
    print("Ternary 3 by 5 column multisets", dict(small))
    print("Weighted examples", dict(weighted))
    print("Sharp covers and private vertices passed for dimensions 1 through 12.")
