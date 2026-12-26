"""Exact author checks for reverse-dilation.md."""

import sys
from collections import Counter
from itertools import combinations, product
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_both_signs import directions
from check_monotone_runs import data
from check_propagating_changes import endpoints, radius, solve
from check_real_exchange_cutoff import corr, exchange, require, slope


def polynomial(a, p, peaks):
    steps = {2 * p + s: exchange(a, s) for s in range(1, p + 1)}
    free = [i for i in range(len(a)) if any(u[i] for u in steps.values())]
    survivors = []
    for k in peaks:
        coeff = Counter()
        for h, v in steps.items():
            coeff[h] += slope(a, k, v)
            for j, w in steps.items():
                coeff[h + j] -= corr(v, w, k)
        nonzero = sorted(d for d in coeff if coeff[d])
        r = radius(k, peaks)
        if r >= 2 * p:
            require(not nonzero, "unexpected surviving term")
            survivors.append(k)
        else:
            expected = (2 * p if r < p else 4 * p) + r + 1
            require(nonzero and nonzero[0] == expected and coeff[expected] < 0, "exit")
    return steps, free, survivors


def correction(a, p, m, free, survivors, d):
    n = len(a) // 2
    _, y = directions(a)
    v = [-x for x in y]
    v[d] += n
    v[-1 - d] -= n
    require(
        sum(v) == 0
        and all(i in free or (1 - 2 * a[i]) * x >= 0 for i, x in enumerate(v)),
        "first movement",
    )
    for k in survivors:
        j = abs(k)
        require(d < min(j, len(a) - j), "depth")
        excess = a[j + d] - a[-1 - j - d]
        require(excess >= 0 and slope(a, k, v) == 2 * m - n - n * excess, "late slope")
    return v


def family():
    # Both outer four-cell blocks have the same red count. The next four
    # cells agree with their reflections, forcing C(j)=C(-j) for j=4..8.
    stats = Counter()
    for n in range(12, 18):
        size = 2 * n
        mask = (1 << size) - 1
        for x, y, z in product((0, 1), repeat=3):
            if 1 + x != y + z:
                continue
            outer = (
                3 | (x << 3) | (y << (size - 4)) | (z << (size - 3)) | (1 << (size - 2))
            )
            for strip in range(16):
                edge = outer
                for i in range(4):
                    if (strip >> i) & 1:
                        edge |= (1 << (4 + i)) | (1 << (size - 5 - i))
                need = n - edge.bit_count()
                if need < 0:
                    continue
                for inside in combinations(range(8, size - 8), need):
                    word = edge
                    for i in inside:
                        word |= 1 << i
                    blue = mask ^ word
                    count = ((word << 4) & blue).bit_count()
                    if any(
                        ((word << k) & blue).bit_count() != count for k in range(5, 9)
                    ):
                        continue
                    a = [(word >> i) & 1 for i in range(size)]
                    _, m, peaks = data(a)
                    peaks = set(peaks)
                    if count != m or any(
                        k + 1 in peaks and not {-k, -k - 1} <= peaks for k in peaks
                    ):
                        continue
                    require(
                        all(k in peaks and -k in peaks for k in range(4, 9)),
                        "paired test family",
                    )
                    _, free, survivors = polynomial(a, 1, peaks)
                    v = correction(a, 1, m, free, survivors, 1)
                    stats["words"] += 1
                    stats["survivors"] += len(survivors)
                    if 2 * m >= n:
                        v = [1 - 2 * u for u in a]
                    else:
                        stats["low"] += 1
                        cols = [exchange(a, s) for s in range(1, size)]

                        def observe(vec, free=free, survivors=survivors, a=a):
                            return [u for i, u in enumerate(vec) if i not in free] + [
                                slope(a, k, vec) for k in survivors
                            ]

                        solve([observe(col) for col in cols], observe(v))
                    require(all(slope(a, k, v) < 0 for k in survivors), "family slopes")
    print(stats)


def exact(word, p, q, d, expected_rank, expected_m):
    a = list(map(int, word))
    size = len(a)
    n = size // 2
    counts, m, peaks = data(a)
    peaks = set(peaks)
    require(
        sum(a) == n and a[0] == 1 and a[-1] == 0 and 2 * m < n and m == expected_m,
        "word",
    )
    require(
        all(a[i] != a[-1 - i] for i in range(p)) and a[p] == a[-1 - p] == 1, "depth"
    )
    require(q == max(a.index(0), a[::-1].index(1)) and endpoints(a, peaks), "endpoints")
    require(
        all(k + 1 not in peaks or {-k, -k - 1} <= peaks for k in peaks), "reflection"
    )
    steps, free, survivors = polynomial(a, p, peaks)
    survivors.sort()
    require(survivors, "late test unused")
    v = correction(a, p, m, free, survivors, d)
    require(all(slope(a, k, v) < 0 for k in survivors), "strict decrease")
    cols = [exchange(a, s) for s in range(1, size)]
    _, pivots = solve(cols + [v], [0] * size)
    rank = sum(i < len(cols) for i in pivots)
    require(rank == expected_rank, "rank")
    direct = len(cols) not in pivots

    # Keep the prescribed movement outside the free cells. Inside, only
    # the slopes at surviving knots must be reproduced.
    def observe(x):
        if direct:
            return x
        return [x[i] for i in range(size) if i not in free] + [
            slope(a, k, x) for k in survivors
        ]

    w, _ = solve([observe(col) for col in cols], observe(v))
    den = lcm(*(c.denominator for c in w))
    weights = [int(c * den) for c in w]
    z = [sum(c * x for c, x in zip(weights, row)) for row in zip(*cols)]
    require(observe(z) == [den * t for t in observe(v)], "lift")
    require(direct == (z == [den * t for t in v]), "membership")
    require(
        all(i in free or (1 - 2 * a[i]) * x >= 0 for i, x in enumerate(z)), "lift signs"
    )
    print(
        "length",
        size,
        "rank",
        rank,
        "direct",
        direct,
        "mobile",
        len(free),
        "peaks",
        sorted(peaks),
        "survivors",
        survivors,
        "slopes",
        [slope(a, k, v) for k in survivors],
    )
    j = min(k for k in survivors if k > 0)
    lo = j - 2 * p
    hi = max(survivors) + 2 * p
    require(all(k in peaks and -k in peaks for k in range(lo, hi + 1)), "whole run")
    require(
        {y - x for x, y in zip(a[lo : hi - 1], a[lo + 1 : hi])} >= {1, -1},
        "both changes",
    )
    if size in (90, 98):
        k = 6 if size == 90 else 7
        require(
            k in peaks
            and radius(k, peaks) == 0
            and slope(a, k, [1 - 2 * x for x in a]) > 0,
            "uniform fails",
        )
    require(direct == (size == 78), "reported membership")
    t = 512 if size == 98 else 16
    base = t ** (6 * p + 1)
    signed = weights.copy()
    for s in range(1, p + 1):
        signed[s - 1] += den * (base // t ** (2 * p + s))
    total = n * den * base
    ordinary = [den * base - n * x for x in signed]
    if min(ordinary) >= 0:
        f = [
            total * y + sum(u * x for u, x in zip(ordinary, row))
            for y, row in zip(a, zip(*cols))
        ]
        require(sum(f) == n * total, "mass")
        require(
            all(
                f[i]
                == n
                * (
                    (1 - y) * den * base
                    - z[i]
                    - sum(v[i] * den * (base // t**h) for h, v in steps.items())
                )
                for i, y in enumerate(a)
            ),
            "complement",
        )
        other = [total - x for x in f]
        if (
            min(f) >= 0
            and min(other) >= 0
            and max(corr(f, other, k) for k in counts) < m * total**2
        ):
            print("reciprocal amplitude", t)
            return
    raise ValueError("no amplitude")


def obstruction():
    a = list(
        map(
            int,
            "1111101110001100101111101011010000001000000000000101011101100100101011000111111110",
        )
    )
    counts, m, peaks = data(a)
    require(
        len(a) == 82 and sum(a) == 41 and m == 18 and endpoints(a, peaks), "obstruction"
    )
    require(
        peaks == [-16] + list(range(-14, -6)) + [1] + list(range(7, 15))
        and a[:6] == [1] * 5 + [0]
        and a[-2:] == [1, 0],
        "paired",
    )
    _, free, survivors = polynomial(a, 1, set(peaks))
    js = sorted(k for k in survivors if k > 0)
    plus = [
        d
        for d in range(min(js))
        if (d in free or not a[d]) and (81 - d in free or a[81 - d])
    ]
    minus = [
        d
        for d in range(min(js))
        if (d in free or a[d]) and (81 - d in free or not a[81 - d])
    ]
    require(
        js == [9, 10, 11, 12] and plus == [4, 5, 6, 8] and minus == [0, 1, 8], "depths"
    )

    def score(d):
        return sum(t * (a[j + d] - a[81 - j - d]) for j, t in zip(js, [4, 2, 1, 0]))

    require(
        [score(d) for d in plus] == [-1, -1, -3, -1]
        and [score(d) for d in minus] == [0, 0, -1],
        "obstruction scores",
    )
    require(
        sum(t * slope(a, j, [1 - 2 * x for x in a]) for j, t in zip(js, [4, 2, 1, 0]))
        == 3,
        "uniform cost",
    )
    z = [128 * x + 17 * y + w for x, y, w in zip(a, exchange(a, 1), exchange(a, 4))]
    require(min(z) >= 0 and max(z) <= 128 and sum(z) == 41 * 128, "box")
    require(
        max(corr(z, [128 - t for t in z], k) for k in counts) == 294803 < 18 * 128**2,
        "two distances",
    )


def main():
    obstruction()
    family()
    exact(
        "111110101111011111100000000000010111011100000000000000000001111110111111111100",
        2,
        5,
        3,
        77,
        19,
    )
    exact(
        "11111001111011111110000000000000100111101110000011000100100000000000111111011111111100",
        2,
        5,
        3,
        84,
        21,
    )
    exact(
        "111110011111110111111000000000100001000001010000001100010001100000000111111011111111111100",
        2,
        5,
        3,
        87,
        19,
    )
    exact(
        "11111111010111011111110000000000000000001101000001100000110101100001000000001111111011111111111100",
        2,
        8,
        6,
        96,
        21,
    )


if __name__ == "__main__":
    main()
