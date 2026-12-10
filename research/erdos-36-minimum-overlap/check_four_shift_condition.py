#!/usr/bin/env python3
"""Exact checks for the new four-consecutive-shift condition in Erdős #36."""

from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_plateau_exchanges import correlate_heights, require


@dataclass(frozen=True)
class Case:
    left: str
    right: str
    resolution: int
    denominator: int
    short: tuple
    long: tuple
    limits: tuple = (4, 4)


# The j-th short coefficient uses j/d, and the j-th long coefficient uses L-j/d.
CASES = (
    Case("00", "00", 1, 24, (7, 2), (0, 1)),
    Case("01", "01", 1, 24, (7, 2), (0, 1)),
    Case("01", "10", 1, 60, (15, 8), (3, 0)),
    Case("00", "01", 2, 29, (3, 3, 6, 0), (0, 0, 0, 1)),
    Case("00", "10", 2, 27, (3, 3, 5, 0), (0, 0, 0, 2)),
    Case("00", "11", 2, 17, (2, 2, 3, 0), (0, 0, 0, 1), (3, 4)),
    Case("00", "11", 2, 24, (4, 3, 4, 0), (0, 0, 0, 1), (4, 3)),
)


def convolve(x, y):
    out = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i + j] += a * b
    return out


def subdivide(a, d):
    return [x for x in a for _ in range(d)]


def exchanged(a, denominator, terms):
    """Compute numerator heights by transferring the mass at both ends of each pair."""
    out = [denominator * x for x in a]
    for distance, weight in terms:
        if distance <= 0 or weight == 0:
            continue
        for i in range(len(a) - distance):
            j = i + distance
            transfer = weight * (a[j] - a[i])
            out[i] += transfer
            out[j] -= transfer
    require(
        min(out) >= 0 and max(out) <= denominator and sum(out) == denominator * sum(a),
        "box and mass",
    )
    return out


def case_profile(a, case):
    fine = subdivide(a, case.resolution)
    terms = list(enumerate(case.short, 1))
    terms.extend((len(fine) - j, t) for j, t in enumerate(case.long, 1))
    return exchanged(fine, case.denominator, terms)


def smoothing_kernel(case):
    p = case.short
    return [*reversed(p), case.denominator - 2 * sum(p), *p]


def native_stencils(case):
    """Integer coefficients at native offsets -4,...,5 for each fine-grid phase."""
    kernel = smoothing_kernel(case)
    weights = convolve(kernel, kernel)
    d = case.resolution
    result = []
    for phase in range(d):
        row = [0] * 10
        for j, weight in enumerate(weights, -4 * d):
            k, remainder = divmod(j + phase, d)
            row[4 + k] += (d - remainder) * weight
            if remainder:
                row[5 + k] += remainder * weight
        require(sum(row) == d * case.denominator**2, "interpolated stencil mass")
        result.append(row)
    return result


def end_residual(a, b, case):
    # At the left edge, first form the lost convolution outside the board,
    # then the restored mass and the long-distance transfers on the board.
    radius = len(case.short)
    outer = [
        -sum(case.short[j - 1] * a[i + j] for j in range(-i, radius + 1)) for i in range(-radius, 0)
    ]
    inner = []
    for i in range(radius):
        cross = sum(case.long[j - 1] * (b[j - 1 - i] - a[i]) for j in range(i + 1, radius + 1))
        inner.append(a[i] * sum(case.short[i:]) + cross)
    return outer + inner


def middle_allowances(case):
    d = case.resolution
    a = subdivide(list(map(int, case.left)), d)
    b = subdivide(list(map(int, case.right)), d)
    ac, bc = [1 - x for x in a], [1 - x for x in b]
    kernel = smoothing_kernel(case)

    def positive_part(x, y, phase):
        estimates = convolve(kernel, end_residual(x, y, case))
        bins = {}
        for i, coefficient in enumerate(estimates, -4 * d):
            cell = (i + phase) // d
            bins[cell] = bins.get(cell, 0) + coefficient
        return sum(max(0, c) for c in bins.values())

    return [
        (
            positive_part(a, b, r) + positive_part(bc, ac, r),
            positive_part(b, a, r) + positive_part(ac, bc, r),
        )
        for r in range(d)
    ]


def overlap_defects(a, case, lags):
    """Direct full correlations of the source and moved profiles on the fine grid."""
    d = case.resolution
    old = correlate_heights(subdivide(a, d), 1)
    new = correlate_heights(case_profile(a, case), case.denominator)
    kernel = smoothing_kernel(case)
    weights = convolve(kernel, kernel)
    size = d * len(a)

    def at(k):
        return old[k + size - 1] if -size < k < size else 0

    return [
        new[k + size - 1] - sum(w * at(k + j - 4 * d) for j, w in enumerate(weights)) for k in lags
    ]


def boundary_margin(case, stencils, deficits):
    # At these lags only the first and last nine native cells can occur.
    # The defect is affine in their unspecified bits by the proof in the note.
    length, d = 24, case.resolution
    size = length * d
    a = list(map(int, case.left)) + [0] * (length - 4) + list(map(int, reversed(case.right)))
    positive = list(range(1, 5 * d)) + list(range(size - 5 * d + 1, size))
    lags = [0] + positive + [-k for k in positive]
    base = overlap_defects(a, case, lags)
    maximum = base.copy()
    coefficients = []
    for i in range(2, length - 2):
        a[i] = 1
        single = overlap_defects(a, case, lags)
        a[i] = 0
        delta = [x - y for x, y in zip(single, base)]
        if 9 <= i < length - 9:
            require(not any(delta), "dependence outside the boundary neighborhoods")
        coefficients.append(delta)
        maximum = [y + max(0, c) for y, c in zip(maximum, delta)]
    margins = []
    for j, k in enumerate(lags):
        witness = a.copy()
        for i, row in enumerate(coefficients, 2):
            witness[i] = int(row[j] > 0)
        require(overlap_defects(witness, case, [k])[0] == maximum[j], "attained affine maximum")
        index, phase = divmod(abs(k), d)
        # c(0)=0 and m>=3 at lengths of at least 20.
        extra = 2 * stencils[phase][4 - index] if index <= 4 else 0
        # At index 3 the ten native knots start at -1 in the oriented
        # coordinates. Every four-knot window reaching across zero contains c(0).
        limit = case.limits[int(k < 0)] if index >= 3 else 4
        margins.append(deficits[limit][phase] + extra - maximum[j])
    return min(margins)


def check_stencils():
    masks = {
        limit: [
            bits
            for bits in product((0, 1), repeat=10)
            if all(any(bits[j : j + limit + 1]) for j in range(10 - limit))
        ]
        for limit in (3, 4)
    }
    for case in CASES:
        stencils = native_stencils(case)
        deficits = {
            limit: [
                min(sum(x * w for x, w in zip(bits, row)) for bits in patterns) for row in stencils
            ]
            for limit, patterns in masks.items()
        }
        allowances = middle_allowances(case)
        edge = boundary_margin(case, stencils, deficits)
        signed = list(zip(deficits[case.limits[0]], deficits[case.limits[1]]))
        print(case.left, case.right, case.limits, signed, allowances, edge, flush=True)
        require(
            all(p > a and n > b for (p, n), (a, b) in zip(signed, allowances)) and edge > 0,
            "four-shift margin in every phase",
        )


def case_for(word, positive, negative):
    comp = word.translate(str.maketrans("01", "10"))
    for w, p, n in [
        (word, positive, negative),
        (word[::-1], negative, positive),
        (comp, negative, positive),
        (comp[::-1], positive, negative),
    ]:
        for case in CASES:
            if (
                w.startswith(case.left)
                and w.endswith(case.right[::-1])
                and p <= case.limits[0]
                and n <= case.limits[1]
            ):
                return case
    return None


def longest_run(counts, peak):
    longest = current = 0
    for value in counts:
        current = current + 1 if value == peak else 0
        longest = max(current, longest)
    return longest


def small_boards():
    triples = fours = one_sided = 0
    for length in range(2, 19, 2):
        for red in combinations(range(length), length // 2):
            a = [0] * length
            for i in red:
                a[i] = 1
            counts = correlate_heights(a, 1)
            m = max(counts)
            run = longest_run(counts, m)
            if run <= 3 and length <= 14:
                new = correlate_heights(exchanged(a, 12, [(1, 4), (length - 1, 1)]), 12)
                require(max(new) <= 144 * m - 8, "three-shift bound")
                triples += 1
            positive = longest_run(counts[length:], m)
            negative = longest_run(counts[: length - 1], m)
            # Orient the adverse sign from the red board end toward the blue end.
            if a[0] != a[-1] and (positive if a[0] else negative) <= 2:
                smoothed = correlate_heights(exchanged(a, 3, [(1, 1)]), 3)
                oriented = smoothed if a[0] else smoothed[::-1]
                require(
                    max(oriented[length - 1 :]) <= 9 * m - 1 and max(oriented) <= 9 * m,
                    "one-sided bound for arbitrarily long opposite plateaus",
                )
                one_sided += 1
            if run <= 4:
                case = case_for("".join(map(str, a)), positive, negative)
                solid_opposite = a[0] == a[1] != a[-1] == a[-2]
                uncovered = solid_opposite and positive == negative == 4
                require((case is None) == uncovered, "coverage of the end and sign patterns")
                if case:
                    new = correlate_heights(case_profile(a, case), case.denominator)
                    require(
                        max(new) < case.resolution * case.denominator**2 * m,
                        "short four-shift case",
                    )
                    fours += 1
    require((triples, fours) == (4492, 65352) and one_sided == 32446, "short-board case counts")
    print(f"Checked {triples} short three-shift cases and {fours} short four-shift cases.")
    print(f"Checked {one_sided} short one-sided smoothing cases.")


def controls():
    a = list(map(int, "100100011101110111100000"))
    length = len(a)
    old = correlate_heights(a, 1)
    active = [i + 1 - length for i, t in enumerate(old) if t == max(old)]
    require(active == [-7, 2, 3, 5, 6, 7] and max(old) == 6, "source triple")
    pairs = [
        (i, i + k)
        for k in active
        for i in range(length)
        if 0 <= i + k < length and a[i] and not a[i + k]
    ]
    require(len({i for i, _ in pairs}) == len({j for _, j in pairs}) == 12, "endpoint test")
    for den, terms, expected in [(3, [(1, 1)], 54), (12, [(1, 4), (length - 1, 1)], 844)]:
        new = correlate_heights(exchanged(a, den, terms), den)
        require(
            max(new) == expected
            and [i + 1 - length for i, t in enumerate(new) if t == expected] == [5],
            "endpoint correction at lag five",
        )
    a = list(map(int, "000111111000"))
    require(
        max(correlate_heights(exchanged(a, 12, [(1, 4), (11, 1)]), 12)) == 432
        and max(correlate_heights(case_profile(a, CASES[0]), 24)) == 1644,
        "centered control",
    )


def residual_example():
    word = list(map(int, "11000000111101110100"))
    length = len(word)
    counts = correlate_heights(word, 1)
    active = [i + 1 - length for i, value in enumerate(counts) if value == max(counts)]
    require(
        max(counts) == 5 and active == [-8, -7, -6, -5, 2, 3, 4, 5], "two signed four-shift runs"
    )
    endpoints = {
        v
        for k in active
        for i in range(length)
        if 0 <= i + k < length and word[i] and not word[i + k]
        for v in (i, i + k)
    }
    require(len(endpoints) == length, "all cells in residual example are endpoints")
    improved = correlate_heights(exchanged(word, 3, [(2, 1)]), 3)
    require(
        max(improved) == 43 and improved.count(43) == 1 and improved[length - 1 + 3] == 43,
        "residual example improves at distance two",
    )


if __name__ == "__main__":
    check_stencils()
    small_boards()
    controls()
    residual_example()
    print("Verified the endpoint correction and both four-shift controls.")
