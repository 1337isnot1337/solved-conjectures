#!/usr/bin/env python3
"""Exact checks for the lag-band relaxation, phase-word compression and equality cases."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_refinement import area, overlap_grid


def mask_pair(early, late, k):
    """Ordered phase contribution, with both colors zero outside the physical cells."""
    n = len(early)
    first = sum(early[i] * (1 - late[i + k]) for i in range(n) if 0 <= i + k < n)
    second = sum(late[i] * (1 - early[i + k + 1]) for i in range(n) if 0 <= i + k + 1 < n)
    return first + second


def word_data(word):
    """Return physical cell means and signed lag averages on the length-two interval."""
    n = len(word[0][0])
    assert sum(length for _, length in word) == 1 and all(length >= 0 for _, length in word)
    means = tuple(sum(length * mask[i] for mask, length in word) for i in range(n))
    pairs = {}
    for j, (late, length) in enumerate(word):
        diagonal = (late, late)
        pairs[diagonal] = pairs.get(diagonal, 0) + length**2 / 2
        for early, early_length in word[:j]:
            key = (early, late)
            pairs[key] = pairs.get(key, 0) + early_length * length
    bands = tuple(Q(2, n) * sum(mass * mask_pair(s, t, k) for (s, t), mass in pairs.items())
                  for k in range(-n, n))
    return means, bands


def direct_bands(values, n):
    """Independent physical quadrature. Overlap is affine between fine-grid knots."""
    q, rem = divmod(len(values), n)
    assert not rem and q > 0
    grid = overlap_grid(values, q)
    return tuple(Q(2, n) * area(grid, k, q) for k in range(-n, n))


def affine_relation(points):
    """Find a nonzero rational dependence with coefficient sum zero."""
    columns = [(Q(1), *p) for p in points]
    rows = [list(row) for row in zip(*columns)]
    pivots = []
    for j in range(len(columns)):
        i = len(pivots)
        pivot = next((r for r in range(i, len(rows)) if rows[r][j]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][j] for x in rows[i]]
        for r, row in enumerate(rows):
            if r != i:
                rows[r] = [x - row[j] * y for x, y in zip(row, rows[i])]
        pivots.append(j)
    free = next(j for j in range(len(columns)) if j not in pivots)
    direction = [Q(0)] * len(columns)
    direction[free] = 1
    for i, j in enumerate(pivots):
        direction[j] = -rows[i][free]
    assert all(sum(x * v for x, v in zip(r, direction)) == 0 for r in zip(*columns))
    return direction


def compress(word):
    """Move mass only between existing occurrences of the same mask."""
    word = list(word)
    n = len(word[0][0])
    for mask in sorted({s for s, _ in word}):
        while True:
            points, positions = [], []
            prefix = [Q(0)] * n
            for j, (other, length) in enumerate(word):
                if other == mask:
                    positions.append(j)
                    points.append(tuple(prefix))
                    if len(points) == n + 2:
                        break
                else:
                    prefix = [p + length * (t - s) for p, t, s in zip(prefix, other, mask)]
            if len(points) <= n + 1:
                break
            direction = affine_relation(points)
            step = min(word[j][1] / d for j, d in zip(positions, direction) if d > 0)
            for j, d in zip(positions, direction):
                word[j] = (mask, word[j][1] - step * d)
            word = [(s, length) for s, length in word if length]
    return word


def check_words():
    rng = Random(36)
    validations = 0
    for n in (1, 2, 3, 4):
        masks = list(product((0, 1), repeat=n))
        for trial in range(4):
            # Keep the exact denominators small while testing every mask and
            # repeatedly redistributing several of them on the same word.
            repeated = rng.sample(masks, min(len(masks), 4))
            phases = masks + repeated * (n + 2 + trial)
            rng.shuffle(phases)
            counts = [rng.randint(1, 3) for _ in phases]
            total = sum(counts)
            word = [(s, Q(count, total)) for s, count in zip(phases, counts)]
            # Integer fine-grid correlation followed by exact trapezoids.
            values = [s[i] for i in range(n) for s, count in zip(phases, counts) for _ in range(count)]
            means, bands = word_data(word)
            assert bands == direct_bands(values, n)
            short = compress(word)
            assert len(short) < len(word)
            assert all(sum(s == mask for s, _ in short) <= n + 1 for mask in masks)
            assert word_data(short) == (means, bands)
            validations += 1
    return validations


def outer_twice_counts(bits):
    """Twice the two ordered triangle counts before dividing by the phase grid size squared."""
    q = len(bits) // 2
    first, second = bits[:q], bits[q:]
    plus = minus = zeros = ones = 0
    for x, y in zip(reversed(first), reversed(second)):
        plus += x * (2 * zeros + 1 - y)
        minus += (1 - x) * (2 * ones + y)
        zeros += 1 - y
        ones += y
    return plus, minus


def check_four_bands():
    profile = tuple(int(c) for c in "0001111001111000")
    complement = tuple(1 - x for x in profile)
    four = (Q(5, 32), Q(11, 32), Q(11, 32), Q(5, 32))
    eight = tuple(Q(x, 64) for x in (1, 19, 17, 27, 27, 17, 19, 1))
    for minimizer in (profile, complement):
        assert direct_bands(minimizer, 2) == four
        assert direct_bands(minimizer, 4) == eight
    half = (1,) * 8 + (0,) * 8
    assert direct_bands(half, 2) == (0, 0, Q(1, 2), Q(1, 2))
    typed = [((0, 0), 1), ((0, 1), 2), ((1, 1), 2), ((1, 0), 2), ((0, 0), 1)]
    assert word_data([(s, Q(v, 8)) for s, v in typed]) == ((Q(1, 2), Q(1, 2)), four)

    equalities = set()
    count = 0
    for marked in combinations(range(16), 8):
        bits = tuple(int(i in marked) for i in range(16))
        a, b = outer_twice_counts(bits)
        assert min(a, b) <= 20  # 20 / (2 * 8**2) = 5/32
        if min(a, b) == 20:
            equalities.add(bits)
        count += 1
    assert equalities == {profile, complement}
    return count


if __name__ == '__main__':
    print(f"Preserved all means and signed band averages in {check_words()} exact word compressions.")
    print(f"Checked {check_four_bands()} balanced binary eighth-grid profiles and both equality cases.")
