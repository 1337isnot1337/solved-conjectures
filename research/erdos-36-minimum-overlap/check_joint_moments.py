#!/usr/bin/env python3
"""Exact checks for first moments, permutation mixtures, and incompatible pair data."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from random import Random

from check_bands import word_data


def joint_data(word):
    means, bands = word_data(word)
    moment = [Q(0), Q(0)]
    start = Q(0)
    for mask, length in word:
        for i in (0, 1):
            moment[i] += mask[i] * length * (start + length / 2)
        start += length
    assert start == 1
    return (*means, *moment, bands[-1], bands[0])


def check_conditional_order(word):
    occurrences = {}
    for j, (mask, length) in enumerate(word):
        occurrences.setdefault(mask, []).append((j, length))
    masses = {s: sum(length for _, length in values) for s, values in occurrences.items()}
    average = [Q(0)] * 6
    probability = Q(0)
    for sample in product(*occurrences.values()):
        draw = list(zip(occurrences, sample))
        weight = prod(length / masses[s] for s, (_, length) in draw)
        ordered = [(s, masses[s]) for s, _ in sorted(draw, key=lambda item: item[1][0])]
        average = [x + weight * y for x, y in zip(average, joint_data(ordered))]
        probability += weight
    assert probability == 1 and tuple(average) == joint_data(word)


def check_incompatible_pairs():
    a = tuple(Q(k, 4) for k in (1, 3, 3, 1))
    m = tuple(Q(k, 32) for k in (7, 9, 15, 1))
    # Each array is a separate feasible joint realization of its row and means.
    words = {
        (0, 1): ['11']*3 + ['00']*4 + ['01']*8 + ['11'],
        (0, 2): ['00', '01', '01', '11'],
        (0, 3): ['01', '00', '00', '10'],
        (1, 2): ['01', '11', '11', '10'],
        (1, 3): ['11', '10', '10', '00'],
        (2, 3): ['00']*3 + ['11']*4 + ['10']*8 + ['00'],
    }
    X = {(i, i): mass - mass**2/2 - m[i] for i, mass in enumerate(a)}
    expected = [(3, 19), (0, 28), (2, 2), (10, 10), (28, 0), (19, 3)]
    for ((i, j), masks), counts in zip(words.items(), expected, strict=True):
        word = [(tuple(map(int, mask)), Q(1, len(masks))) for mask in masks]
        ai, aj, _, _, x, y = joint_data(word)
        assert (ai, aj) == (a[i], a[j]) and (64*x, 64*y) == counts
        assert x - y == a[i] - m[i] - m[j]
        X[i, j] = x
        X[j, i] = a[j] * (1 - a[i]) - y

    bands = []
    for k in range(-4, 4):
        first = sum(x for (i, j), x in X.items() if j - i == k)
        second = sum(a[i] * (1 - a[j]) - x for (i, j), x in X.items() if j - i == k+1)
        bands.append((first + second) / 2)
    assert bands == [Q(k, 64) for k in (1, 19, 22, 22, 22, 22, 19, 1)]
    assert m[1] == a[1]**2/2 and m[2] == a[2]-a[2]**2/2
    forced = [((1, 0), Q(1, 4)), ((1, 1), Q(1, 2)), ((0, 1), Q(1, 4))]
    assert joint_data(forced) == (a[1], a[2], m[1], m[2], Q(1, 32), Q(1, 32))
    assert X[1, 2] == Q(5, 32)


def pair_support(a, b, coefficients):
    labels = ((0, 0), (1, 0), (0, 1), (1, 1))
    low, high = max(Q(0), a + b - 1), min(a, b)
    maxima = []
    for order in permutations(labels):
        def value(u):
            d = low + (high - low) * u
            masses = dict(zip(labels, (1 - a - b + d, a - d, b - d, d)))
            _, _, mx, my, x, _ = joint_data([(s, masses[s]) for s in order])
            return sum(c * v for c, v in zip(coefficients, (mx, my, x)))

        left, mid, right = (value(u) for u in (Q(0), Q(1, 2), Q(1)))
        quadratic = 2 * (left + right - 2 * mid)
        linear = right - left - quadratic
        assert value(Q(1, 4)) == left + linear / 4 + quadratic / 16
        maximum = max(left, right)
        if quadratic < 0:
            vertex = -linear / (2 * quadratic)
            if 0 < vertex < 1:
                maximum = max(maximum, value(vertex))
        maxima.append(maximum)
    return max(maxima)


def weighted_bands(a, m, upper):
    X = {(i, i): a[i] - a[i]**2 / 2 - m[i] for i in range(4)}
    for (i, j), x in upper.items():
        X[i, j] = x
        X[j, i] = a[j] * (1 - a[i]) + a[i] - m[i] - m[j] - x
    bands = []
    for k in range(-4, 4):
        first = sum(v for (i, j), v in X.items() if j - i == k)
        second = sum(a[i] * (1 - a[j]) - v for (i, j), v in X.items() if j - i == k + 1)
        bands.append((first + second) * Q(1, 2))
    weights = (0, 0, 7, 11, 11, 7, 0, 0)
    return sum(w * v for w, v in zip(weights, bands)) / 36


def check_fixed_means():
    a = tuple(Q(k, 4) for k in (1, 3, 3, 1))
    pairs = list(combinations(range(4), 2))
    rows = [(12, 4, 24), (21, 7, 42), (0, 0, 0), (6, 18, 24), (35, 21, 42), (20, 12, 24)]
    maxima = [pair_support(a[i], a[j], row) for (i, j), row in zip(pairs, rows)]
    assert maxima == [Q(75, 16), Q(525, 64), 0, Q(747, 64), Q(1869, 64), Q(267, 16)]
    constant = Q(1173, 8)
    # Equality of affine functions follows from zero and the ten coordinate vectors.
    for t in range(-1, 10):
        moments = [Q(i == t) for i in range(4)]
        upper = {p: Q(4 + k == t) for k, p in enumerate(pairs)}
        penalties = sum(alpha * moments[i] + beta * moments[j] + gamma * upper[i, j]
                        for (i, j), (alpha, beta, gamma) in zip(pairs, rows))
        assert 216 * weighted_bands(a, moments, upper) == constant - penalties
    lower = (constant - sum(maxima)) / 216
    assert Q(33, 10)**2 < 11 and (148 - 3 * Q(33, 10)) / 392 < lower == Q(1625, 4608)
    return lower


if __name__ == '__main__':
    rng = Random(360)
    for trial in range(12):
        masks = list(product((0, 1), repeat=2)) * 2
        rng.shuffle(masks)
        counts = [rng.randrange(1, 5) for _ in masks]
        check_conditional_order([(s, Q(n, sum(counts))) for s, n in zip(masks, counts)])
    check_incompatible_pairs()
    print("Checked 12 exact permutation mixtures, six feasible pair witnesses, and their incompatibility.")
    print(f"Certified the fixed-mean lower bound {check_fixed_means()} across all 144 quadratics.")
