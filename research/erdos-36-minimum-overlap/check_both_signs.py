"""Exact tests of the two sign choices in both-signs.md."""

import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_cell_transfers import (
    check_implementation,
    columns,
    expansions,
    gradients,
    signatures,
    slopes,
)
from check_end_depths import endpoint_counts, moved_peak
from check_real_exchange_cutoff import corr, require, slope


def directions(a):
    size = len(a)
    z = [0, *a, 0]
    common = [
        (i + 1) * (z[i + 2] - x) + (size - i) * (z[i] - x) for i, x in enumerate(a)
    ]
    x = common.copy()
    y = common.copy()
    x[-1] += size
    y[0] += size
    return x, y


def inspect(a):
    size = len(a)
    b = [1 - x for x in a]
    counts = {k: corr(a, b, k) for k in range(-size, size + 1)}
    peak = max(counts.values())
    knots = [k for k, c in counts.items() if c == peak]
    x, y = directions(a)
    for v in (x, y):
        require(sum(v) == 0, "mass")
        require(
            all(0 <= (1 - 2 * bit) * t <= size + 1 for bit, t in zip(a, v)),
            "inward and bounded",
        )

    # Test the formulas at all signed nonzero lags, even away from the peak.
    sides = {}
    for sign, favored, other in [(1, x, y), (-1, y, x)]:
        ratios = []
        for j in range(1, size):
            k = sign * j
            cost = (
                2 * counts[k]
                + (size - j) * (counts[k] - counts[k - sign])
                + (size + j) * (counts[k] - counts[k + sign])
            )
            h = 1 - sign * (a[j] - a[-1 - j])
            require(slope(a, k, favored) == -cost, "favored")
            require(slope(a, k, other) == size * h - cost, "other")
            if counts[k] == peak and h:
                ratios.append(F(cost, size * h))
        sides[sign] = min(ratios, default=F(2))
    return peak, knots, sides


def screen():
    total = lags = missing = extra = 0
    for n in range(1, 8):
        size = 2 * n
        for red in combinations(range(size), n):
            a = [int(i in red) for i in range(size)]
            peak, knots, sides = inspect(a)
            x, y = directions(a)
            total += 1
            lags += 2 * (size - 1)
            # If the negative side is isolated, use x. Reverse for y.
            mix = None
            for sign, v in [(-1, x), (1, y)]:
                if all(k + sign not in knots for k in knots if k * sign > 0):
                    require(max(slope(a, k, v) for k in knots) <= -2 * peak, "isolated")
                    den = 2 * size * (size + 1) ** 2
                    new, _ = moved_peak([den * u + t for u, t in zip(a, v)], den)
                    require(new <= F(peak, n) - F(4 * peak - 1, 2 * den * n), "gap")
                    mix = v
            if mix is not None:
                missing += 1
                require(sides[1] + sides[-1] > 1, "isolated test")
            elif sides[1] + sides[-1] > 1:
                extra += 1
            if sides[1] + sides[-1] > 1:
                lo = max(0, 1 - sides[-1])
                hi = min(1, sides[1])
                t = F(lo + hi, 2)
                v = [q * t.denominator + (r - q) * t.numerator for q, r in zip(x, y)]
                require(max(slope(a, k, v) for k in knots) < 0, "mixture")
    print(
        "words, signed lags, isolated-side words, additional mixtures",
        total,
        lags,
        missing,
        extra,
    )


def example(word, t, rank, den, target, lag, worst):
    a = list(map(int, word))
    n = len(a) // 2
    peak, knots, sides = inspect(a)
    require(endpoint_counts(a, knots) == (n, n), "endpoint coverage")
    require(t < sides[1] and 1 - t < sides[-1], "strict interval")
    x, y = directions(a)
    v = [t.denominator * i + t.numerator * (j - i) for i, j in zip(x, y)]
    rows = gradients(a, knots)
    cols = columns(a)
    require(
        min(max(slopes(rows, col)) for col in cols) >= 0,
        "single distance first-order control",
    )
    require(tuple(max(slopes(rows, z)) for z in (x, y, v)) == worst, "slopes")
    actual, (coeff,) = expansions(cols, [v])
    require(actual == rank, "dimension")
    if rank == len(a) - 2:
        normal = [s[0] for s in signatures(cols)]
        require(all(slopes([normal], col) == [0] for col in cols), "normal")
        require(slopes([x, y], normal) == [-5, 545], "unique mixture")
    require(target < F(peak, n), "strict target")
    check_implementation(a, v, coeff, den, target, [lag])
    print(word, "rank", rank, "peak before reflection", target, "lag", lag)


if __name__ == "__main__":
    example(
        "1111001101010000001101",
        F(1, 110),
        20,
        2**17,
        F(5359923519, 11811160064),
        4,
        (-10, 34, -1056),
    )
    example(
        "10100100000111111101001100",
        F(1, 5),
        25,
        2**13,
        F(7742215, 16777216),
        -5,
        (9, 40, -7),
    )
    screen()
