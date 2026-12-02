#!/usr/bin/env python3
"""Exact checks of the restriction inequality in small residue spaces."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def prime_supports(primes, cutoff):
    for size in range(len(primes) + 1):
        for support in combinations(range(len(primes)), size):
            if prod(primes[i] for i in support) <= cutoff:
                yield support


def assert_positive_semidefinite(matrix):
    """Symmetric Gaussian elimination with exact zero-pivot checks."""
    dimension = len(matrix)
    for i in range(dimension):
        pivot = matrix[i][i]
        assert pivot >= 0
        if pivot == 0:
            assert all(matrix[j][i] == 0 for j in range(i + 1, dimension))
            continue
        for j in range(i + 1, dimension):
            factor = matrix[j][i] / pivot
            for k in range(j, dimension):
                matrix[k][j] -= factor * matrix[k][i]


def check(primes, cutoff, allowed):
    points = list(product(*(range(p) for p in primes)))
    supports = list(prime_supports(primes, cutoff))
    survivor_mask = sum(
        1 << index
        for index, point in enumerate(points)
        if all(value in residues for value, residues in zip(point, allowed))
    )
    weights = [Fraction(p - len(residues), len(residues))
               for p, residues in zip(primes, allowed)]
    bound = sum(prod(weights[i] for i in support) for support in supports)

    # Products of nonzero-residue indicators, with 0 as the local baseline,
    # span the entire space of allowed functions on the supported moduli.
    basis_masks = []
    for support in supports:
        for values in product(*(range(1, primes[i]) for i in support)):
            basis_masks.append(sum(
                1 << index
                for index, point in enumerate(points)
                if all(point[i] == value for i, value in zip(support, values))
            ))
    survivors = survivor_mask.bit_count()
    matrix = [[
        bound * Fraction((first & second).bit_count(), len(points))
        - Fraction((first & second & survivor_mask).bit_count(), survivors)
        for second in basis_masks
    ] for first in basis_masks]
    assert_positive_semidefinite(matrix)

    # The extremizer uses only the hit indicator at each prime.
    scores = []
    for point in points:
        factors = [w if x in residues else -1
                   for w, x, residues in zip(weights, point, allowed)]
        score = sum(prod(factors[i] for i in support) for support in supports) / bound
        scores.append(score)
    assert all(score == 1 for i, score in enumerate(scores) if survivor_mask >> i & 1)
    assert sum(score * score for score in scores) / len(points) == 1 / bound
    print(f"cutoff={cutoff} dimension={len(basis_masks)} G={bound}")


if __name__ == "__main__":
    for cutoff in (5, 14, 21, 35):
        check((3, 5, 7), cutoff, ({1}, {0, 2, 4}, {1, 3, 4, 5, 6}))
