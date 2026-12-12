#!/usr/bin/env python3
"""Exact five-port boundary and nonvanishing certificates, standard library only."""

from collections import Counter
from itertools import combinations, product


EDGES = list(combinations(range(5), 2))
BOUNDARIES = [x for x in product(range(1, 5), repeat=5) if sum(x) % 5 == 0]
S = [1] * len(BOUNDARIES)
D = [[int((x[i] + x[j]) % 5 == 0) for x in BOUNDARIES] for i, j in EDGES]


def inner(a, b):
    return sum(x * y for x, y in zip(a, b))


def vector(b, coefficients):
    return [b + sum(c * d[i] for c, d in zip(coefficients, D))
            for i in range(len(BOUNDARIES))]


def rank_mod(matrix, prime=101):
    a = [[x % prime for x in row] for row in matrix]
    rank = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[pivot], a[rank] = a[rank], a[pivot]
        inv = pow(a[rank][col], -1, prime)
        a[rank] = [(x * inv) % prime for x in a[rank]]
        for i in range(len(a)):
            if i != rank and a[i][col]:
                scale = a[i][col]
                a[i] = [(x - scale * y) % prime for x, y in zip(a[i], a[rank])]
        rank += 1
    return rank


def main():
    assert len(BOUNDARIES) == 204
    types = Counter(tuple(e for e, di in enumerate(D) if di[i])
                    for i in range(len(BOUNDARIES)))
    assert types[()] == 4
    assert Counter(len(es) for es in types) == {0: 1, 2: 30, 3: 20}
    for es, count in types.items():
        assert count == 4
        if es:
            assert len(set.intersection(*(set(EDGES[e]) for e in es))) == 1
    assert rank_mod(list(zip(S, *D))) == 11

    gram = [[inner(a, b) for b in D] for a in D]
    assert gram == [[48 if i == j else 12 if set(e) & set(f) else 0
                     for j, f in enumerate(EDGES)] for i, e in enumerate(EDGES)]
    assert [inner(S, d) for d in D] == [48] * 10

    matchings = [(i,) for i in range(10)]
    matchings += [(i, j) for i, j in combinations(range(10), 2)
                  if not set(EDGES[i]) & set(EDGES[j])]
    assert len(matchings) == 25
    for matching in matchings:
        covered = set().union(*(set(EDGES[i]) for i in matching))
        cs = [-1 if i in matching else int(bool(set(e) & covered))
              for i, e in enumerate(EDGES)]
        values = vector(0, cs)
        assert min(values) == 0
        for i in range(len(BOUNDARIES)):
            degree = sum(di[i] for di in D)
            if degree == 3:
                assert values[i] > 0
        assert any(values[i] > 0 and sum(di[i] for di in D) == 2
                   for i in range(len(BOUNDARIES)))

    # Verify the entire linear subspace in type I, without sampling coefficients.
    for i, e in enumerate(EDGES):
        base = [s - d for s, d in zip(S, D[i])]
        assert inner(D[i], base) == 0
        for j, f in enumerate(EDGES):
            if not set(e) & set(f):
                assert inner(D[i], D[j]) == 0
                # Type II is itself a nonnegative tensor with both pairings zero.
                both = [s - a - b for s, a, b in zip(S, D[i], D[j])]
                assert min(both) == 0 and max(both) == 1
                assert inner(both, D[i]) == inner(both, D[j]) == 0

    cycle = {tuple(sorted((i, (i + 1) % 5))) for i in range(5)}
    cycle_tensor = vector(0, [int(e in cycle) for e in EDGES])
    for i, x in enumerate(BOUNDARIES):
        prefixes = [0]
        for value in x[:-1]:
            prefixes.append((prefixes[-1] + value) % 5)
        count = 5 - len(set(prefixes))
        assert cycle_tensor[i] == count
        # Directly solve all five internal edge values from the initial one.
        direct = sum(all((start + p) % 5 != 0 for p in prefixes)
                     for start in range(5))
        assert count == direct
    assert sum(cycle_tensor) == 240
    print('Verified all 204 boundaries, 51 support types, and rank eleven.')
    print('Verified the Gram entries and all 25 matching generators.')
    print('Verified both zero-pair forms and the five-cycle tensor identity.')


if __name__ == '__main__':
    main()
