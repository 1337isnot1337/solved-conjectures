#!/usr/bin/env python3
"""Check reflected-end exchange slopes, mixed correlations and explicit competitors."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_four_shift_condition import exchanged, subdivide
from check_opposite_end_exchanges import at, direction, linear
from check_plateau_exchanges import correlate_heights, require


def cross(left, right, k):
    return sum(x * y for x, y in zip(left, right[k:]))


def runs(counts, peak):
    i = 1
    while i < len(counts) - 1:
        if counts[i] != peak:
            i += 1
            continue
        first = i
        while counts[i] == peak:
            i += 1
        yield first, i - 1


def inventory(a):
    counts = correlate_heights(a, 1)
    length = len(a)
    return [[at(counts, sign * j) for j in range(length + 1)] for sign in (1, -1)]


def transport_formula(a, counts, radius):
    length = len(a)
    blue = [1 - x for x in a]
    red_energy = [-cross(a, a, j) for j in range(length + 1)]
    blue_energy = [-cross(blue, blue, j) for j in range(length + 1)]
    columns = {
        (1, 0): counts[1],
        (0, 1): counts[0],
        (0, 0): red_energy,
        (1, 1): blue_energy,
    }
    profiles = [columns[a[i], a[length - 1 - i]] for i in range(radius)]
    weights = [(s, s + 1) for s in range(1, radius + 1)]
    total = sum(w for _, w in weights)
    denominator = 3 * total + 1
    kernel = [(0, denominator - 2 * total)] + [
        (sg * s, w) for s, w in weights for sg in (-1, 1)
    ]
    moved = correlate_heights(exchanged(a, denominator, weights), denominator)
    checked = 0
    for sg, own in zip((1, -1), counts):
        for k in range(2 * radius, length - 2 * radius + 1):
            predicted = 0
            for displacement, mass in kernel:
                j = k + displacement
                inner = denominator * own[j]
                for s, w in weights:
                    for i, profile in enumerate(profiles[:s]):
                        v = j + i
                        inner += w * (
                            profile[v + 1]
                            - profile[v]
                            - profile[v - s + 1]
                            + profile[v - s]
                        )
                predicted += mass * inner
            require(predicted == at(moved, sg * k), "full two-color transport identity")
            checked += 1
    return checked


def strip(a):
    return next(
        (i for i, (x, y) in enumerate(zip(a, reversed(a))) if x == y), len(a) // 2
    )


def evidence(a):
    length = len(a)
    h = strip(a)
    counts = inventory(a)
    peak = max(map(max, counts))
    odd = [x - y for x, y in zip(a, reversed(a))]
    even = [x + y - 1 for x, y in zip(a, reversed(a))]
    slopes = quadratic = positive = mono = concave = 0
    for sign, (own, other) in enumerate((counts, counts[::-1])):
        signed = 1 - 2 * sign
        oriented = a if sign == 0 else [1 - x for x in a]
        for left, right in runs(own, peak):
            if left == right:
                require(linear(a, direction(a, 1), signed * left) <= -2, "singleton")
                continue
            rate = other[left + 1] - other[left]
            flat = all(
                other[j] == other[left] + rate * (j - left)
                for j in range(left, right + 1)
            )
            matched = all(
                a[j] == a[length - 1 - j] == a[left] for j in range(left, right)
            )
            concave_partner = all(
                other[j - 1] + other[j + 1] <= 2 * other[j]
                for j in range(left, right + 1)
            )
            for k in range(left, right + 1):
                depth = min(k - left + 1, right - k + 1)
                for s in range(1, depth + 1):
                    actual = linear(a, direction(a, s), signed * k)
                    if matched:
                        require(
                            actual == 0 if s < depth else actual < 0,
                            "constant matched colors",
                        )
                        mono += 1
                    if s <= h and concave_partner:
                        losses = 2 * peak - own[k - s] - own[k + s]
                        require(actual <= -losses, "concave reflected counts")
                        concave += 1
                    if s > h or not flat:
                        continue
                    deficits = [
                        (peak - own[j], other[k] + rate * (j - k) - other[j])
                        for j in (k - s, k + s)
                    ]
                    first, last = oriented[0], oriented[s - 1]
                    predicted = -sum(
                        (2 - bit) * x + bit * y
                        for bit, (x, y) in zip((first, last), deficits)
                    )
                    require(actual == predicted, "first-exit boundary coefficients")
                    slopes += 1
                if not flat:
                    continue
                # Test the full ordered even/odd correlation, including nonsymmetric p,q.
                for p in range(1, min(depth - 1, h) + 1):
                    for q in range(1, min(depth - p, h) + 1):
                        radius = p + q
                        direct = cross(direction(even, p), direction(even, q), k)
                        direct += cross(direction(odd, p), direction(odd, q), k)
                        below = []
                        for j in (k - radius, k + radius):
                            active_deficit = peak - own[j]
                            other_deficit = other[k] + rate * (j - k) - other[j]
                            below.append(
                                (active_deficit, other_deficit)
                                if sign == 0
                                else (other_deficit, active_deficit)
                            )
                        (pl, ml), (pr, mr) = below
                        predicted = 2 * (1 - odd[0]) * pl + 2 * (1 + odd[0]) * ml
                        predicted += (2 - odd[p - 1] - odd[q - 1]) * pr + (
                            2 + odd[p - 1] + odd[q - 1]
                        ) * mr
                        require(direct == predicted, "ordered mixed coefficient")
                        quadratic += 1
                        positive += int(direct > 0)
    identities = sum(
        transport_formula(a, counts, r) for r in range(1, min(3, length // 4) + 1)
    )
    return slopes, quadratic, positive, mono, concave, identities


def check_move(
    word, cut, numerator, denominator, expected, expected_peaks, expected_strip
):
    a = list(map(int, word))
    counts = inventory(a)
    peak = max(map(max, counts))
    length = len(a)
    signed = {
        sg * j for cs, sg in zip(counts, (1, -1)) for j, v in enumerate(cs) if v == peak
    }
    require(
        signed == set(expected_peaks) and strip(a) == expected_strip,
        "contact set and end depth",
    )
    incident = {
        i
        for k in signed
        for i in range(length)
        if 0 <= i + k < length and a[i] and not a[i + k]
    }
    incident |= {
        i + k
        for k in signed
        for i in range(length)
        if 0 <= i + k < length and a[i] and not a[i + k]
    }
    require(len(incident) == length, "every cell is an endpoint")
    fine = subdivide(a, cut.denominator)
    heights = exchanged(fine, denominator, [(cut.numerator, numerator)])
    peak_numerator = max(correlate_heights(heights, denominator))
    require(
        Fraction(2 * peak_numerator, len(fine) * denominator**2) == expected,
        "full normalized peak",
    )
    return a


def check_examples():
    paired = {sg * k for sg in (1, -1) for k in (2, 4, 5, 6, 7, 8, 9)}
    a = check_move(
        "10010000111111101100000110",
        Fraction(3, 2),
        2,
        5,
        Fraction(146, 325),
        paired,
        4,
    )
    more = {sg * k for sg in (1, -1) for k in range(2, 7)} | {12}
    b = check_move(
        "10000011111101100111000010", Fraction(3, 2), 1, 2, Fraction(23, 52), more, 2
    )
    bent = {1, 2, 3, 4, 5, 7, -2, -3, -4, -5, -7, -8, -9}
    c = check_move("101110000010011110", Fraction(1), 1, 3, Fraction(35, 81), bent, 2)
    same_ends = {sg * k for sg in (1, -1) for k in range(2, 7)} | {10, 11}
    d = check_move(
        "00100011111100111110000100",
        Fraction(3, 2),
        1,
        3,
        Fraction(17, 39),
        same_ends,
        0,
    )
    red_energy = [-cross(d, d, k) for k in range(len(d) + 1)]
    require(d[:2] == d[-2:] == [0, 0], "only red autocorrelation is selected")
    for side in inventory(d):
        for left, right in runs(side, 6):
            if right > left:
                for k in range(left, right + 1):
                    curvature = (
                        red_energy[k - 1] + red_energy[k + 1] - 2 * red_energy[k]
                    )
                    require(
                        curvature < 0 if k in (left, right) else curvature <= 0,
                        "curvature certificate",
                    )
    require(inventory(c)[1][1:6] == [3, 4, 4, 4, 4], "bent reflected curve in control")
    for word, width in ((a, 5), (b, 4)):
        # At the exact two thresholds, test a finite-amplitude mixture and all native slopes.
        fine = subdivide(word, 4)
        old = inventory(fine)
        peak = max(old[0])
        left, right = next((l, r) for l, r in runs(old[0], peak) if r - l == 4 * width)
        midpoint = (left + right) // 2
        terms = [(s, s + 1) for s in range(1, width + 1)]
        denominator = 2 * sum(w for _, w in terms)
        moved = correlate_heights(exchanged(fine, denominator, terms), denominator)
        require(at(moved, midpoint) == peak * denominator**2, "protected at W/4")
        require(
            all(
                linear(fine, direction(fine, s), midpoint) == 0
                for s in range(1, 2 * width + 1)
            ),
            "protected at W/2",
        )
    return [a, b, c, d]


def main():
    totals = [0] * 6
    boards = 0
    for n in range(1, 7):
        for red in combinations(range(2 * n), n):
            a = [int(i in red) for i in range(2 * n)]
            totals = [x + y for x, y in zip(totals, evidence(a))]
            boards += 1
    for a in check_examples():
        for factor in (1, 2, 4):
            totals = [x + y for x, y in zip(totals, evidence(subdivide(a, factor)))]
    print(
        f"{boards} balanced words through 12 cells plus four examples at three scales"
    )
    print(
        f"{totals[0]} boundary slopes, {totals[1]} ordered quadratic coefficients ({totals[2]} positive)"
    )
    print(f"{totals[3]} constant-color slopes and {totals[4]} concave-partner slopes")
    print(
        f"{totals[5]} signed finite-amplitude transport identities including equal and unequal ends"
    )
    print("Exact fractional-distance competitors and both protected thresholds passed")


if __name__ == "__main__":
    main()
