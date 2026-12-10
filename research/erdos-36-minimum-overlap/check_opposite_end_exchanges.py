#!/usr/bin/env python3
"""Exact signed counts for the opposite-end exchange theorems in Erdős #36."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_four_shift_condition import convolve, exchanged, longest_run, subdivide
from check_plateau_exchanges import correlate_heights, require


def at(counts, lag):
    center = len(counts) // 2
    return counts[center + lag] if -center <= lag <= center else 0


def stencil(row, function, k):
    radius = len(row) // 2
    return sum(w * function(k - j) for j, w in enumerate(row, -radius))


def response(a, width, terms, denominator):
    length = len(a)
    weights = dict(terms)
    radius = max(weights)
    kernel = [weights.get(abs(j), 0) for j in range(-radius, radius + 1)]
    kernel[radius] = denominator - 2 * sum(weights.values())
    require(radius <= width, "short exchanges stay within the two solid ends")
    square = convolve(kernel, kernel)
    old = correlate_heights(a, 1)
    new = correlate_heights(exchanged(a, denominator, terms), denominator)

    def extended_negative(t):
        return at(old, -t) if t >= 0 else -t + at(old, t)

    def imbalance(t):
        if t < 0:
            return t
        if t > length:
            return length - t
        return at(old, t) - at(old, -t)

    for k in range(length + 1):
        negative = stencil(square, extended_negative, k)
        positive = negative + denominator * stencil(kernel, imbalance, k)
        require(negative == at(new, -k) and positive == at(new, k), "two convolution identities")


def direction(a, s):
    length = len(a)
    return [sum(a[j] - a[i] for j in (i - s, i + s) if 0 <= j < length) for i in range(length)]


def linear(a, v, k, denominator=1):
    return sum(
        v[i] * (denominator - a[i + k]) - a[i] * v[i + k]
        for i in range(max(0, -k), min(len(a), len(a) - k))
    )


def signed_test(a, width, counts):
    peak = max(counts)
    length = len(a)
    magnitudes = range(1, length)
    active_positive = [k for k in magnitudes if at(counts, k) == peak]
    active_negative = [k for k in magnitudes if at(counts, -k) == peak]
    require(all(k > width for k in active_negative), "negative contact outside the solid ends")

    def total(k):
        return at(counts, k) + at(counts, -k)

    lowered_negative = set()
    for s in range(1, width + 1):
        v = direction(a, s)
        for k in active_positive:
            require(
                linear(a, v, k) == total(k - s) + total(k + s) - 2 * total(k),
                "positive slope from the even sum",
            )
        for k in active_negative:
            slope = linear(a, v, -k)
            require(
                slope == 2 * (at(counts, -k - s) + at(counts, -k + s) - 2 * peak) and slope <= 0,
                "negative slope from the negative counts",
            )
            if slope < 0:
                lowered_negative.add(k)
    negative_run = longest_run([at(counts, -k) for k in magnitudes], peak)
    require(
        (len(lowered_negative) == len(active_negative)) == (negative_run <= 2 * width),
        "first-order coverage of the negative contacts",
    )


def short_boards():
    boards = mixtures = 0
    for length in range(2, 15, 2):
        for middle in combinations(range(1, length - 1), length // 2 - 1):
            a = [0] * length
            for i in (0, *middle):
                a[i] = 1
            width = min(a.index(0), a[::-1].index(1))
            signed_test(a, width, correlate_heights(a, 1))
            boards += 1
            if length <= 12:
                fine = subdivide(a, 2)
                weights = [(s, 1 + s % 3) for s in range(1, 2 * width + 1)]
                response(fine, 2 * width, weights, 3 + 2 * sum(w for _, w in weights))
                mixtures += 1
    # This feasible exchange has a negative central convolution coefficient.
    response([1, 1, 1, 0, 0, 0], 3, [(1, 1)], 1)
    print(
        f"Checked signed slopes on {boards} boards and full responses on {mixtures + 1} profiles."
    )


def peak_at(heights, denominator, maximum, lags):
    counts = correlate_heights(heights, denominator)
    center = len(heights) - 1
    require(
        max(counts) == maximum
        and [i - center for i, x in enumerate(counts) if x == maximum] == lags,
        "exact peak and all maximizing shifts",
    )


def check_endpoints(a, active):
    length = len(a)
    endpoints = {
        j
        for k in active
        for i in range(length)
        if 0 <= i + k < length and a[i] and not a[i + k]
        for j in (i, i + k)
    }
    require(len(endpoints) == length, "every cell participates in a maximizing pair")


def four_run_correction(a):
    length = len(a)
    counts = correlate_heights(a, 1)
    m = max(counts)
    if longest_run(counts, m) > 4:
        return 0, 0
    d = [x - y for x, y in zip(a, reversed(a))]
    overshoots = set()
    for u in range(1, length - 3):
        if all(at(counts, u + i) == m for i in range(4)):
            if at(counts, u - 1) == m - 1 and d[u - 1] == 1 and d[u + 2] == -1:
                require(at(counts, -u - 2) < m, "missing second middle partner")
                overshoots.add(u + 1)
            if at(counts, u + 4) == m - 1 and d[u] == 1 and d[u + 3] == -1:
                require(at(counts, -u - 1) < m, "missing first middle partner")
                overshoots.add(u + 2)
    rounded = correlate_heights(exchanged(a, 3, [(1, 1)]), 3)
    require(
        {i + 1 - length for i, v in enumerate(rounded) if v > 9 * m} == overshoots,
        "the two end-bit patterns characterize every overshoot",
    )
    if overshoots:
        require(max(rounded) == 9 * m + 1, "one ninth overshoot at a bad knot")
    else:
        repaired = exchanged(a, 36, [(1, 12), (length - 1, 1)])
        require(max(correlate_heights(repaired, 36)) <= 1296 * m - 12, "one over 108 repair")
    return 1, int(bool(overshoots))


def check_middle_shifts():
    cases = exceptions = 0
    for length in range(2, 19, 2):
        for red in combinations(range(1, length - 1), length // 2 - 1):
            a = [0] * length
            for j in (0, *red):
                a[j] = 1
            case, exception = four_run_correction(a)
            cases += case
            exceptions += exception
    require((cases, exceptions) == (17386, 46), "exhaustive four-run condition counts")
    a = list(map(int, "1100000011111111010010011000"))
    active = [-8, -7, -6, -5, 2, 4, 5, 6, 7]
    peak_at(a, 1, 7, active)
    check_endpoints(a, active)
    peak_at(exchanged(a, 36, [(1, 12), (27, 1)]), 36, 8952, [-6])
    require(four_run_correction(a) == (1, 0), "middle partners suffice")
    hard = list(map(int, "110100000001100011111101011111000100"))
    require(four_run_correction(hard) == (1, 1), "separated boundary-pattern control")
    print(
        f"Checked the exact overshoot condition on {cases} short words, including {exceptions} overshoots."
    )


def examples():
    paired = list(map(int, "1100000011111111100100010100"))
    peak_at(paired, 1, 7, [-8, -7, -6, -5, 5, 6, 7, 8])
    check_endpoints(paired, [-8, -7, -6, -5, 5, 6, 7, 8])
    moved = exchanged(subdivide(paired, 8), 3, [(7, 1)])
    peak_at(moved, 3, 500, [-54, 54])
    require(Fraction(500, 8 * 9 * 14) == Fraction(125, 252), "paired normalized peak")

    a = list(map(int, "110100000001100011111101011111000100"))
    length = len(a)
    active = [-14, -13, -12, -11, 3, 4, 5, 6]
    peak_at(a, 1, 9, active)
    check_endpoints(a, active)
    left = [a[max(0, i - 1)] - a[i] for i in range(length)]
    right = [a[min(length - 1, i + 1)] - a[i] for i in range(length)]
    vectors = [left, right, [-1] + [0] * (length - 1), [0] * (length - 1) + [1]]
    contacts = (5, -12)

    def bilinear(v, w):
        return -sum(
            v[i] * w[i + k] for k in contacts for i in range(max(0, -k), min(length, length - k))
        )

    require(
        [sum(linear(a, v, k) for k in contacts) for v in vectors] == [1, -1, 0, 0],
        "linear coefficient row on the two protected knots",
    )
    require(
        [[bilinear(v, w) for w in vectors] for v in vectors]
        == [[0, -1, 0, -1], [1, 0, -1, 0], [0, 0, 0, 0], [1, 1, 0, 0]],
        "quadratic coefficient matrix",
    )

    baseline = exchanged(a, 12, [(1, 4), (35, 1)])
    peak_at(baseline, 12, 1296, [-12, 5])
    expected = {1: (7, -7), 2: (-32, -34), 35: (-16, 16), 34: (-36, 24)}
    for s, slopes in expected.items():
        require(
            tuple(linear(baseline, direction(a, s), k, 12) for k in contacts) == slopes,
            "derivatives at the two remaining contacts",
        )
    peak_at(exchanged(a, 3, [(2, 1)]), 3, 76, [3, 5])

    for subdivision in (2, 4, 8, 16):
        # Shift weight 1/96 outwards from one of the two permitted distance intervals.
        d = subdivision
        den = 96 * d
        profiles = (
            ([(d, den // 3 - d), (35 * d, den // 12), (d + 1, d)], 768, -12),
            ([(d, den // 3), (35 * d, den // 12 - d - 1), (35 * d - 1, d)], 5184, 5),
        )
        for terms, scale, lag in profiles:
            expected_peak = (Fraction(1, 2) - Fraction(1, scale * d)) * 18 * d * den**2
            require(expected_peak.denominator == 1, "integral peak numerator")
            peak_at(exchanged(subdivide(a, d), den, terms), den, int(expected_peak), [lag * d])

    # Independently replay the integral obstruction on an eighth-cell grid.
    d = 8
    lengths = [(1, 2), (3, 1), (8, 2)]
    end_widths = [(2, 1), (5, 3), (7, 1)]
    terms = lengths + [(d * length - s, w) for s, w in end_widths]
    denominator = 32
    fine = exchanged(subdivide(a, d), denominator, terms)
    counts = correlate_heights(fine, denominator)
    p = [sum(w for s, w in lengths if j < s) for j in range(d)]
    e = [sum(w for s, w in end_widths if j < s) for j in range(d)]
    excess = sum(at(counts, d * k) for k in contacts) - 2 * 9 * d * denominator**2
    require(
        2 * excess == sum((p[j] - p[~j]) * (e[j] - e[~j]) for j in range(d)) and excess > 0,
        "nonconstant fractional transfers increase the two-knot sum",
    )
    print(
        "Verified the paired and separated words, the two-band obstruction and both range extensions."
    )


if __name__ == "__main__":
    short_boards()
    check_middle_shifts()
    examples()
