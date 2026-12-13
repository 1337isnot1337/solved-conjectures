"""Arithmetic checks for recovering a connected shell from its exterior.

The sample is only a cubic shell with three labelled fibres. No assertion of
an incidence extension or of a 99-graph enters this check.
"""

from itertools import combinations, combinations_with_replacement, product
from math import isqrt, prod


def profiles():
    shifts = {
        t for t in combinations_with_replacement(range(-12, 13), 3)
        if sum(t) == 0 and max(t) - min(t) <= 12
        and all(v % 3 == 2 for v in t)
        and sum(v * v for v in t) % 24 == 6
    }
    assert shifts == {(-1, -1, 2), (-7, 2, 5)}
    # The two lifts have fibre sums (-1,-1,2) or (5,5,2) in some order.
    small = [(2, -1, -1), (-1, 2, -1), (-1, -1, 2)]
    large = [(2, 5, 5), (5, 2, 5), (5, 5, 2)]
    for u, v in product(small + large, repeat=2):
        dot = sum(a * b for a, b in zip(u, v))
        assert ((dot + 3) % 12 == 0) == (
            (u in large) == (v in large) and u.index(2) != v.index(2)
        )
    residues = {
        tuple(sum(c * a for c, a in zip(coeff, row)) % 12 for row in small)
        for coeff in product(range(12), repeat=3)
    }
    assert len(residues) == 48
    # Cases after excluding -2 and absolute values above 2.
    cases = set()
    for neg, pos, two in product(range(17), repeat=3):
        if pos + 2 * two != neg or neg + pos + 4 * two != 12:
            continue
        cases.add((neg, pos, two))
        if two == 2:
            continue
        weights = [1] * pos + [2] * two
        total = 10 * two + 2 * sum(a * b for a, b in combinations(weights, 2))
        fibre_loss = min(
            sum(weights[i] * weights[j] for i, j in combinations(range(len(weights)), 2)
                if fibres[i] == fibres[j])
            for fibres in product(range(3), repeat=len(weights))
        )
        path_loss = neg - 3 * two
        assert total - fibre_loss - path_loss < 26
    assert cases == {(6, 6, 0), (5, 3, 1), (4, 0, 2)}
    return len(residues), sorted(shifts)


def determinant(a):
    """Fraction-free elimination. Only positive definite inputs are used."""
    a = [r.copy() for r in a]
    n = len(a)
    prev = 1
    for k in range(n - 1):
        pivot = a[k][k]
        assert pivot > 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j], rem = divmod(pivot * a[i][j] - a[i][k] * a[k][j], prev)
                assert rem == 0
        prev = pivot
    return a[-1][-1]


def prime(n):
    # Lucas certificates for the two larger primes.
    if n < 10**9:
        return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))
    g, factors = {
        586924590578663: (5, [2, 7, 41923185041333]),
        41923185041333: (2, [2, 2, 7, 19, 107, 736476443]),
    }[n]
    assert prod(factors) == n - 1 and all(prime(p) for p in factors)
    return pow(g, n - 1, n) == 1 and all(pow(g, (n - 1) // p, n) != 1 for p in factors)


def sample():
    # Each row gives the neighbour in fibres 0, 1, 2 in that order.
    graph = [
        (11, 18, 29), (8, 20, 35), (5, 13, 26), (6, 14, 33),
        (10, 15, 30), (2, 16, 31), (3, 19, 34), (9, 22, 28),
        (1, 23, 27), (7, 12, 25), (4, 17, 24), (0, 21, 32),
        (9, 16, 33), (2, 19, 32), (3, 21, 35), (4, 22, 27),
        (5, 12, 30), (10, 23, 34), (0, 20, 28), (6, 13, 29),
        (1, 18, 31), (11, 14, 24), (7, 15, 26), (8, 17, 25),
        (10, 21, 29), (9, 23, 35), (2, 22, 33), (8, 15, 31),
        (7, 18, 32), (0, 19, 24), (4, 16, 34), (5, 20, 27),
        (11, 13, 28), (3, 12, 26), (6, 17, 30), (1, 14, 25),
    ]
    sites = range(36)
    for i, row in enumerate(graph):
        assert all(j // 12 == k and j != i and i in graph[j] for k, j in enumerate(row))
    for i, j in combinations(sites, 2):
        assert len(set(graph[i]).intersection(graph[j])) + int(i in graph[j]) <= 1
    assert determinant([[3 * (i == j) - (i in graph[j]) for j in range(1, 36)]
                        for i in range(1, 36)]) == 2420126183223
    n, rem = divmod(determinant([[4 * (i == j) + (i in graph[j]) for j in sites]
                                 for i in sites]), 112)
    assert rem == 0
    # Recompute on the direct sum of A11 lattices.
    columns = [(i, (i // 12) * 12 + 11) for i in sites if i % 12 != 11]

    def form(i, j):
        return 4 * (i == j) + (i in graph[j])

    gram = [[form(i, j) + form(u, v) - form(i, v) - form(u, j)
             for j, v in columns] for i, u in columns]
    assert determinant(gram) == 12**3 * n
    primes = (2, 3, 7, 11, 586924590578663)
    assert all(prime(p) for p in primes)
    assert 3 * n == 8 * prod(primes)
    return prod(primes)


if __name__ == "__main__":
    print("Residue subgroup order and normalized sums:", profiles())
    print("Squarefree criterion on the sample:", sample())
