#!/usr/bin/env python3
"""Exact integer checks for the end transfers in five-consecutive-shifts.md."""

import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_clustered_shifts import allowance, stencils
from check_four_shift_condition import (
    Case,
    convolve,
    exchanged,
    smoothing_kernel,
    subdivide,
)
from check_plateau_exchanges import correlate_heights, require

D, T = 4078, 373
SHORT = (629, 315, 869)
SCALE = 2 * D**2
SPECIAL = (0, 0, T, T)
PREFIXES = [(T,) * h + (0,) * (4 - h) for h in range(5)]
ROWS = [
    [2057792, 4114170, 6241408, 8433428, 6241408, 4114170, 2057792, 0],
    [755161, 3042528, 5329722, 7502673, 7502673, 5329722, 3042528, 755161],
]


def move(u):
    long = tuple(x - y for x, y in zip(u, (*u[1:], 0)))
    return Case("11", "00", 2, D, (*SHORT, 0), long)


def grouped(kernel, residual, phase):
    bins = [0] * 7
    for j, x in enumerate(convolve(kernel, residual), -6):
        bins[3 + (j + phase) // 2] += x
    return bins


def check_tables():
    require(2 * sum(SHORT) <= D and sum(SHORT) + T <= D, "box")
    case = move(SPECIAL)
    kernel = smoothing_kernel(case)[1:-1]
    require(kernel == [869, 315, 629, 452, 629, 315, 869], "kernel")
    masks = [
        z
        for z in product(range(2), repeat=8)
        if all(any(z[j : j + 5]) for j in range(4))
    ]
    margins = []
    for phase, (row, full) in enumerate(zip(ROWS, stencils(case))):
        require([0, *row, 0] == full and sum(row) == SCALE, "weights")
        loss = min(sum(w * x for w, x in zip(row, z)) for z in masks)
        p = [-869, -1184, -1813, 1813, 1184, 496, -373]
        r = [0, 0, 0, *SPECIAL]
        plus, minus = [
            2 * sum(max(0, c) for c in grouped(kernel, v, phase)) for v in (p, r)
        ]
        require((plus, minus) == allowance(case, phase), "end corrections")
        require(
            (loss, plus, minus)
            == [(6171962, 6171604, 6084376), (6084883, 6084728, 6084376)][phase],
            "central table",
        )
        margins.extend([loss - plus, loss - minus])
        print("phase", phase, "loss", loss, "allowances", plus, minus)
    for q in range(4):
        k, phase = divmod(q, 2)
        loss = 4 * ROWS[phase][3 - k]
        base, reverse = allowance(move(PREFIXES[0]), phase)
        require(base == (9755152, 10616254)[phase] and reverse == 0, "base table")
        margins.append(loss - base - 2 * (4 - q) * T * D)
        if q:
            margins.append(loss - (2 * 869**2 if q == 1 else 0) - 8 * T * D)
    margins.append(8 * D**2 - 7 * D**2)
    require(min(margins) == 155, "minimum slack")
    print("minimum integer margin", min(margins), "over", SCALE)


def central_rows(g, m):
    n = len(g)
    raw = correlate_heights(g, D)
    for q in range(4, n - 7):
        for sign in (1, -1):
            base = raw[n - 1 + sign * q] - m * SCALE
            slope = [g[q + i] - g[n - 1 - q - i] - sign * D for i in range(4)]
            yield sign * q, base, slope


def check_word(a):
    fine = subdivide(a, 2)
    n = len(fine)
    short = list(enumerate(SHORT, 1))
    g = exchanged(fine, D, short)
    counts = correlate_heights(a, 1)
    m = max(counts)
    no_five = all(min(counts[j : j + 5]) < m for j in range(len(counts) - 4))
    rows = list(central_rows(g, m))
    for u in [*PREFIXES, SPECIAL, (11, 53, 347, 89)]:
        terms = [(n - j, t) for j, t in enumerate(move(u).long, 1)]
        f = exchanged(fine, D, short + terms)
        direct = g.copy()
        for i, t in enumerate(u):
            direct[i] -= t
            direct[n - 1 - i] += t
        require(f == direct, "depth representation")
        if u == SPECIAL and a[2] == 0 and a[-3] == 1 and len(a) >= 8:
            require(f == exchanged(fine, D, short + [(n - 6, T)]), "ordinary exchange")
        values = correlate_heights(f, D)
        for k, base, slope in rows:
            predicted = base + sum(x * y for x, y in zip(u, slope))
            require(values[n - 1 + k] - m * SCALE == predicted, "central formula")
        if m >= 4:
            require(
                all(
                    v < m * SCALE
                    for i, v in enumerate(values)
                    if not 4 <= abs(i - n + 1) <= n - 8
                ),
                "outside central range",
            )
        if u == SPECIAL and no_five:
            require(max(values) <= m * SCALE - 155, "full signed peak")
    return no_five, m


def check_gap_test():
    """Exclude two patterns of near-symmetry by ordinary nonnegative distances."""
    # (short coefficients, common numerator transfer, denominator, sign at risk,
    #  expected (minimum loss, positive bound, negative bound, masks, local pairs))
    for short, t, d, sign, expected in [
        (
            SHORT,
            186,
            D,
            1,
            [(6171962, 6661180, 6068064, 4, 12), (6084883, 6828922, 6068064, 3, 18)],
        ),
        (
            (9, 5, 11),
            3,
            56,
            -1,
            [(1130, 1126, 1344, 4, 228), (1127, 1124, 1344, 7, 351)],
        ),
    ]:
        a, b, c = short
        h = a + b + c
        require(2 * h + t <= d, "ordinary box")
        case = Case("11", "00", 2, d, (*short, 0), (0, 0, 0, t))
        base = Case("11", "00", 2, d, (*short, 0), (0, 0, 0, 0))
        kernel = smoothing_kernel(case)[1:-1]
        residual = (
            [-c, -c - b, -h, h - t, c + b - t, c - t, -t]
            if sign == 1
            else [0] * 3 + [t] * 4
        )
        for phase, full in enumerate(stencils(case)):
            row = full[1 : 8 + phase]
            require(sum(row) == 2 * d * d, "ordinary mass")
            for k in range(2):
                q = 2 * k + phase
                loss = 4 * row[3 - k]
                require(
                    loss > allowance(base, phase)[0] + 2 * (4 - q) * t * d,
                    "near positive",
                )
                if q:
                    require(
                        loss > (2 * c * c if q == 1 else 0) + 8 * t * d, "near negative"
                    )
            plus, minus = allowance(case, phase)
            cap = max(plus, minus)
            require(4 * row[1] > cap, "k=2 contains zero")
            coeff = grouped(kernel, residual, phase)
            require(2 * sum(max(0, v) for v in coeff) == cap, "correction")
            masks = []
            least = sum(row)
            for z in product(range(2), repeat=len(row)):
                if not all(any(z[i : i + 5]) for i in range(len(z) - 4)):
                    continue
                loss = sum(w * x for w, x in zip(row, z))
                least = min(loss, least)
                if loss <= cap:
                    starts = [i for i in range(len(z) - 3) if not any(z[i : i + 4])]
                    require(len(starts) == 1, "unique four-run")
                    masks.append(
                        (loss, starts[0], [i for i, x in enumerate(z) if not x])
                    )
            require((minus if sign == 1 else plus) < least, "other sign safe")
            pairs = 0
            for eta in product((-1, 0, 1), repeat=7):
                corr = sum(x * (1 - sign * y) for x, y in zip(coeff, eta))
                for loss, start, contacts in masks:
                    if corr < loss:
                        continue
                    pairs += 1
                    heights = [sign * sum(eta[:j]) for j in range(len(row))]
                    low = min(heights[j] for j in contacts)
                    gaps = [v - low for v in heights[start : start + 4]]
                    if sign == 1:
                        require(eta[:4] == (1,) * 4 and eta[5] == -1, "mirror colors")
                        require(
                            any(
                                all(x >= y for x, y in zip(gaps, p))
                                for p in [(0, 1, 2, 3), (3, 4, 3, 2)]
                            ),
                            "positive gaps",
                        )
                    else:
                        require(gaps[0] >= 2 and gaps[1] >= 1, "negative gaps")
            result = (least, plus, minus, len(masks), pairs)
            require(result == expected[phase], "ordinary table")
            print("ordinary denominator", d, "phase", phase, result)


def main():
    check_tables()
    check_gap_test()
    small = total = 0
    for length in range(4, 17, 2):
        for middle in combinations(range(2, length - 2), length // 2 - 2):
            a = [int(i < 2 or i in middle) for i in range(length)]
            no_five, m = check_word(a)
            total += 1
            small += int(no_five and m < 4)
    print(
        "balanced words with oriented solid ends through 16 cells",
        total,
        "including",
        small,
        "with no five and peak below four",
    )
    for word in [
        "11000000111101110100",
        "1100000111110101000000000010100111111110111001101100",
        "110011111000010000000111100000000111011111111001011100",
    ]:
        a = list(map(int, word))
        require(check_word(a)[0], "example has five contacts")
        fine = subdivide(a, 2)
        g = exchanged(fine, D, list(enumerate(SHORT, 1)))
        m = max(correlate_heights(a, 1))
        rows = list(central_rows(g, m))
        excess = [
            max(base + sum(t * x for t, x in zip(u, slope)) for _, base, slope in rows)
            for u in [*PREFIXES, SPECIAL]
        ]
        print(len(a), "cells, central excesses", excess)
        require(min(excess[:5]) < 0, "ordinary example")
        if len(a) == 54:
            counts = correlate_heights(a, 1)
            middle = len(a) - 1
            gaps = [
                [m - counts[middle - k - j] for j in range(4)]
                for k in range(1, len(a) - 3)
                if min(counts[middle + k : middle + k + 4]) == m
            ]
            require(gaps == [[1, 0, 0, 1], [2, 3, 2, 1]], "positive reflected gaps")
            ordinary = exchanged(
                fine, D, [(1, 629), (2, 315), (3, 869), (len(fine) - 4, 186)]
            )
            require(
                max(correlate_heights(ordinary, D)) < m * SCALE, "ordinary gap test"
            )


if __name__ == "__main__":
    main()
