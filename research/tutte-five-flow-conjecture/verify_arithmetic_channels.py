#!/usr/bin/env python3
"""Exact four-port tensor certificates; standard library only."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


BOUNDARIES = list(product(range(1, 5), repeat=4))
PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
S = [int(sum(x) % 5 == 0) for x in BOUNDARIES]
D = [[int(all((x[i] + x[j]) % 5 == 0 for i, j in pairing))
      for x in BOUNDARIES] for pairing in PAIRINGS]


def combination(coefficients, basis):
    return [sum(c * v[i] for c, v in zip(coefficients, basis))
            for i in range(len(BOUNDARIES))]


def inner(x, y):
    # All tensors here are invariant under simultaneous negation.
    return sum(a * b for a, b in zip(x, y))


def determinant(matrix):
    a = [[Fraction(x) for x in row] for row in matrix]
    result = Fraction(1)
    for k in range(len(a)):
        pivot = next(i for i in range(k, len(a)) if a[i][k])
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            result = -result
        value = a[k][k]
        result *= value
        for i in range(k + 1, len(a)):
            factor = a[i][k] / value
            for j in range(k, len(a)):
                a[i][j] -= factor * a[k][j]
    return result


def six_port_check():
    labels = tuple(range(6))
    pairs = [(part, tuple(i for i in labels if i not in part))
             for part in combinations(labels, 2)]
    triples = [(part, tuple(i for i in labels if i not in part))
               for part in combinations(labels, 3) if 0 in part]

    def matchings(items):
        if not items:
            yield ()
            return
        a = items[0]
        for b in items[1:]:
            rest = tuple(i for i in items if i not in (a, b))
            for tail in matchings(rest):
                yield ((a, b),) + tail

    triple_pairs = list(matchings(labels))
    assert (len(pairs), len(triples), len(triple_pairs)) == (15, 10, 15)
    histogram = Counter()
    for x in product(range(1, 5), repeat=6):
        def active(partition):
            return all(sum(x[i] for i in block) % 5 == 0 for block in partition)
        counts = tuple(sum(active(p) for p in parts)
                       for parts in (pairs, triples, triple_pairs))
        s = int(sum(x) % 5 == 0)
        assert 24 * s == 6 * counts[0] + 4 * counts[1] - 5 * counts[2]
        if s:
            histogram[counts] += 1
    assert histogram == {(0, 6, 0): 60, (2, 3, 0): 240, (4, 0, 0): 120,
                         (5, 1, 2): 360, (9, 0, 6): 40}
    assert sum(histogram.values()) == 820
    print('Verified the six-port relation on all 4096 nonzero boundary tuples.')


def main():
    basis = D + [S]
    gram = [[inner(x, y) for y in basis] for x in basis]
    expected = [[16, 4, 4, 16], [4, 16, 4, 16],
                [4, 4, 16, 16], [16, 16, 16, 52]]
    assert gram == expected
    assert determinant(gram) == 69120
    assert 69120 % 5 == 0 and 69120 % 25 != 0
    radical = [v for v in product(range(5), repeat=4)
               if all(sum(x * y for x, y in zip(row, v)) % 5 == 0
                      for row in gram)]
    assert radical == [(a, a, a, a) for a in range(5)]

    r = combination([Fraction(-2, 3)] * 3 + [1], basis)
    orthogonal = [combination(cs, basis) for cs in
                  ((1, -1, 0, 0), (1, 1, -2, 0), (1, 1, 1, 0))] + [r]
    norms = [24, 72, 72, 20]
    assert [[inner(x, y) for y in orthogonal] for x in orthogonal] == [
        [norms[i] if i == j else 0 for j in range(4)] for i in range(4)]
    assert r[BOUNDARIES.index((1, 1, 1, 2))] == 1

    types = Counter(tuple(d[k] for d in D) for k, s in enumerate(S) if s)
    assert types == {(0, 0, 0): 16, (1, 0, 0): 8, (0, 1, 0): 8,
                     (0, 0, 1): 8, (1, 1, 0): 4, (1, 0, 1): 4,
                     (0, 1, 1): 4}
    e = [[s - d for s, d in zip(S, di)] for di in D]
    assert [[inner(x, y) for y in e] for x in e] == [
        [36 if i == j else 24 for j in range(3)] for i in range(3)]
    assert [[inner(x, y) for y in e] for x in D] == [
        [0 if i == j else 12 for j in range(3)] for i in range(3)]
    for i, pairing in enumerate(PAIRINGS):
        (a, b), (c, d) = pairing
        joined = [sum(int((x[a] + x[b] + z) % 5 == 0)
                      * int((x[c] + x[d] - z) % 5 == 0)
                      for z in range(1, 5)) for x in BOUNDARIES]
        assert joined == e[i]
    print("Verified 256 boundary tuples and all seven nonzero boundary types.")
    print("Verified the Gram determinant, unique mod-5 radical, and primitive norm-20 channel.")
    print("Verified the localized orthogonal basis and all two-vertex channel pairings.")
    six_port_check()


if __name__ == "__main__":
    main()
