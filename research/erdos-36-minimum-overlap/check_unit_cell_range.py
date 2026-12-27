#!/usr/bin/env python3
"""Integer replay for the unit range and longer-window tests in Erdős #36."""

import sys
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_four_shift_condition import exchanged, subdivide
from check_half_cell_range import direct, jump_data, words
from check_plateau_exchanges import correlate_heights, require


def longest(t):
    """Return a longest ternary path of symbols for theta=t/4."""
    triples = tuple(product(range(3), repeat=3))

    @cache
    def extend(a, b, c):
        options = [(a, b, c)]
        for d in range(3):
            if 4 * (b - a + d - c) + t * (c - b) < 0:
                options.append((a, *extend(b, c, d)))
        return max(options, key=len)

    return max((extend(*x) for x in triples), key=len)


def compare_native(a, data, q, den, moves):
    """Equation (2) for all signed integer lags."""
    c, peak, t, d = data
    f = [sum(w for s, w in moves if s > j) for j in range(q)]
    x = den * sum(f)
    y = x - 2 * sum(v * v for v in f)
    z = sum(v * w for v, w in zip(f, reversed(f)))
    _, values = direct(a, peak, q, den, moves)
    for k, raw in c.items():
        calc = q * den**2 * raw - x * d[k] + y * t[k] + z * (t[k - 1] + t[k + 1])
        require(values[(k + len(a)) * q - 1] == calc, "integer strip terms")


def compare_window(a, q, den, moves):
    """Test (7) with its full convolution baseline also off a plateau."""
    fine = subdivide(a, q)
    length = len(fine)
    radius = max(s for s, _ in moves)
    blue = [1 - i for i in fine]
    kernel = [(0, den - 2 * sum(w for _, w in moves))]
    for s, w in moves:
        kernel.extend(((s, w), (-s, w)))
    moved = correlate_heights(exchanged(fine, den, moves), den)
    original = correlate_heights(fine, 1)

    def at(values, i):
        return values[i] if 0 <= i < len(values) else 0

    def conv(bits, i):
        return sum(w * at(bits, i + j) for j, w in kernel)

    tests = 0
    for k in range(2 * radius, length - 2 * radius + 1):
        base = sum(
            v * w * at(original, length - 1 + k + s + t)
            for s, v in kernel
            for t, w in kernel
        )
        error = 0
        for r, w in moves:
            for x in range(r):
                error += w * fine[x] * (conv(blue, k + x) - conv(blue, k + x - r))
                j = length - 1 - k - x
                error += w * blue[-1 - x] * (conv(fine, j) - conv(fine, j + r))
        require(base + error == moved[length - 1 + k], "moving window identity")
        tests += 1
    return tests


def slope_interval(data, positive):
    c, m, t, d = data
    lower, upper = None, None
    for k, z in c.items():
        if z != m or d[k] or (positive and k < 0):
            continue
        bound = -t[k - 1] - t[k + 1]
        if t[k] == 0:
            if bound <= 0:
                return ()
            continue
        cut = Fraction(bound, t[k])
        if t[k] > 0:
            upper = cut if upper is None else min(upper, cut)
        else:
            lower = cut if lower is None else max(lower, cut)
    return lower, upper


def example(word, m, contacts, q, den, moves, target, where, coverage=True):
    a = list(map(int, word))
    data = jump_data(a)
    c, peak, _, _ = data
    require(sum(a) * 2 == len(a) and peak == m, "original word")
    require(sorted(i for i in c if c[i] == m) == contacts, "contacts")
    if coverage:
        points = set()
        for k in contacts:
            for i, x in enumerate(a):
                if x and 0 <= i + k < len(a) and not a[i + k]:
                    points.update((i, i + k))
        require(len(points) == len(a), "endpoint coverage")
    ok, values = direct(a, peak, q, den, moves)
    require(ok and Fraction(max(values), q * den**2) == target, "improved peak")
    require(
        [i for i, v in enumerate(values, 1 - len(a) * q) if v == max(values)] == where,
        "peak lags",
    )
    if max(s for s, _ in moves) <= q:
        compare_native(a, data, q, den, moves)
    print(len(a), "cells, old peak", m, "new peak", target, "fine lags", where)
    return data


def main():
    lengths = [len(longest(t)) for t in range(-17, 18, 2)]
    require(lengths == [7] * 9 + [9, 11, 13, 13, 10, 10, 9, 9, 9], "ternary lengths")
    print("ternary symbols", lengths)
    nine = example(
        "10100010111101111000000101",
        6,
        [-6, -5, -4, -3, -1, 1, *range(3, 12)],
        1,
        7,
        [(1, 2)],
        Fraction(292, 49),
        [6, 7, 8],
    )
    require(slope_interval(nine, False) == (1, 2), "binary interval")
    word = "111010000111111000101011111111111111111111111000000000000000000000000001010111111000011110100000"
    example(
        word,
        24,
        list(range(15, 29)),
        1,
        7,
        [(1, 2)],
        Fraction(1174, 49),
        [18, 19, 20, 23, 24, 25],
        False,
    )
    require(
        "".join(str(1 - int(word[i]) + int(word[-1 - i])) for i in range(15, 28))
        == "2221211101000",
        "ternary symbols",
    )
    mixed = example(
        "110000101000101001111111100100",
        7,
        [-14, *range(-12, -6), 1, 2, 3, 4, 5, 7],
        2,
        70,
        [(1, 5), (2, 12), (3, 5)],
        Fraction(2741, 392),
        [-19],
    )
    require(
        slope_interval(mixed, False) == () and slope_interval(mixed, True) == (2, 4),
        "two signs",
    )
    native = windows = 0
    for n in range(1, 7):
        for a in words(n):
            data = jump_data(a)
            for moves in ([(1, 1), (5, 2), (6, 2)], [(3, 2), (4, 3)], [(6, 5)]):
                compare_native(a, data, 6, 12, moves)
                native += 1
            for moves in ([(1, 1), (3, 2), (5, 2)], [(2, 2), (5, 1), (7, 2)]):
                windows += compare_window(a, 3, 12, moves)
    print("native profiles", native, "window comparisons", windows)


if __name__ == "__main__":
    main()
