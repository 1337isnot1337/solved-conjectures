#!/usr/bin/env python3
"""Cell counts, a finite obstruction to averaging, and sharp first-order supports."""

import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_plateau_exchanges import (
    correlate_heights,
    derivative,
    moves,
    require,
    verify_move,
)

POSITIVE = "11000100100001111101010011"
HARD = "0000010110011110101111111010110011000000"
LAW = (-7, -5, -4, -3, -2, -1, 6, 9, 10, 13)
# Nonnegative sums of signed contact rows. The individual rows are used too.
SUMS = [
    {-7: 576, 4: 104, 5: 196, 6: 18, 10: 1330, 12: 335, 15: 715},
    {-7: 136, 1: 76, 5: 135, 10: 1624, 16: 1},
    {-4: 685, 4: 195, 5: 685, 6: 801, 7: 315, 9: 5482, 13: 10793},
    {-3: 1, 6: 11},
    {-4: 35, -2: 6, 9: 283, 10: 43, 13: 523},
    {2: 5, 9: 9, 10: 36, 12: 18},
    {-2: 113, 10: 117, 13: 248, 17: 36},
    {-2: 1, 13: 6},
    {-7: 7857, -4: 197, -2: 13270, 10: 7483, 12: 9945, 13: 20972, 15: 5061},
    {-7: 112, -2: 80, 10: 75, 11: 23, 13: 231, 15: 30},
    {-2: 1094, 7: 1250, 10: 1005, 13: 843, 15: 652},
    {-7: 145, -2: 140, 10: 156, 13: 279},
    {-7: 77, -2: 7, 6: 3, 10: 228},
]


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def table(word, scale=1):
    a = [int(x) for x in word for _ in range(scale)]
    L = len(a)
    require(2 * sum(a) == L, "mass")
    red = sum(x << i for i, x in enumerate(a))
    blue = (1 << L) - 1 - red
    counts = correlate_heights(a, 1)
    m = max(counts)
    K = [j + 1 - L for j, v in enumerate(counts) if v == m]
    seen = set()
    bits = {s: moves(red, blue, s) for s in range(1, L)}
    rows = {}
    for k in K:
        for i, x in enumerate(a):
            if x and 0 <= i + k < L and not a[i + k]:
                seen.update((i, i + k))
        rows[k] = [0] + [derivative(red, blue, k, *bits[s]) for s in range(1, L)] + [0]
    require(len(seen) == L, "endpoint test")
    return a, m, rows, red


def check_cells():
    a, m, rows, _ = table(POSITIVE)
    L = len(a)
    w = [2, 2, 3, 4, 2, 5, 2, 2, 5, 1, 2, 2, 4, 3, 2, 3, 3, 3, 4, 2, 3, 3, 3, 2, 2, 2]
    require(
        m == 6
        and list(rows) == [-13, -12, -10, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 6],
        "peaks",
    )
    gaps = []
    for k in rows:
        ell = [int(0 <= i + (-k if x else k) < L) for i, x in enumerate(a)]
        d = [
            sum(0 <= i + j < L and x != a[i + j] for j in (k, -k))
            for i, x in enumerate(a)
        ]
        T = [2 * u - v for u, v in zip(d, ell, strict=True)]
        gaps.append(6 * dot(w, T) - dot(w, w) - 9 * sum(ell))
        for j in rows:
            slope = sum(
                (y - z) * u
                for y, z, u in zip(
                    ell,
                    d,
                    [
                        sum(0 <= i + h < L and x != a[i + h] for h in (j, -j))
                        for i, x in enumerate(a)
                    ],
                    strict=True,
                )
            )
            require(slope == rows[k][abs(j)], "cell identity")
    require(min(gaps) == 15, "cell certificate")
    for s in range(L):
        require(
            any(min(r[s], r[s + 1]) >= 0 for r in rows.values()), "one real distance"
        )
    print("Cell margin times nine", min(gaps))


def direction(a, s):
    return [
        sum(a[i + j] - x for j in (-s, s) if 0 <= i + j < len(a))
        for i, x in enumerate(a)
    ]


def check_barrier(a, rows):
    L = len(a)
    require(set(LAW) <= rows.keys(), "law support")
    U, V = (
        [sum(v) for v in zip(*(direction(a, f(abs(k))) for k in LAW), strict=True)]
        for f in (lambda j: j, lambda j: L - j)
    )
    G = [1 - 2 * x for x in a]
    require((max(map(abs, U)), max(map(abs, V))) == (15, 4), "box bounds")

    def lin(v):
        return sum(
            v[i] * (1 - a[i + k]) - a[i] * v[i + k]
            for k in LAW
            for i in range(L)
            if 0 <= i + k < L
        )

    def cross(v, w):
        return sum(v[i] * w[i + k] for k in LAW for i in range(L) if 0 <= i + k < L)

    vec = [U, V, G]
    require(list(map(lin, vec)) == [7, 3, 24], "linear coefficients")
    mat = [[cross(v, w) + cross(w, v) for v in vec] for w in vec]
    require(
        mat == [[-1350, -72, 69], [-72, -48, 21], [69, 21, 56]],
        "quadratic coefficients",
    )
    # Bounds after mixing in at most 1/100000 of any law of contact shifts.
    scale = 100000
    require(10 * L * 20 < scale, "linear perturbation")
    require(
        10 * L * 2 * 20**2 < 4 * scale and 10 * L * 2 * 20 < scale,
        "quadratic perturbation",
    )
    require(70**2 * 19 + 22**2 * 670 < 9 * 4 * 670 * 19, "completion of squares")
    print("Checked the two orientations of the averaging obstruction.")


def check_support(rows):
    L = len(HARD)
    tests = list(rows.values())
    for mix in SUMS:
        require(mix and min(mix.values()) > 0, "row signs")
        tests.append(
            [sum(t * rows[k][j] for k, t in mix.items()) for j in range(L + 1)]
        )
    masks = [sum(1 << j for j, v in enumerate(row) if v >= 0) for row in tests]

    def cover(family, r, real=False):
        count = 0
        for subset in combinations(family, r):
            z = sum(1 << j for j in subset)
            if real:
                z |= z << 1
            require(any(z & mask == z for mask in masks), "uncovered support")
            count += 1
        return count

    sizes = (
        cover(sorted({abs(k) for k in rows}), 7),
        cover(range(1, L), 3),
        cover(range(L), 2, True),
    )
    require(sizes == (19448, 9139, 780), "support counts")
    print("Excluded supports", sizes)


def check_move(scale, S, weights):
    a, m, rows, red = table(HARD, scale)
    require(m == 8 * scale and len(S) == len(set(S)) and min(weights) > 0, "move data")
    require(
        max(dot(weights, [r[s] for s in S]) for r in rows.values()) == -1,
        "strict slopes",
    )
    verify_move(red, len(a), m, S, weights)
    print("Verified the full peak using", len(S), "distances on subdivision", scale)


if __name__ == "__main__":
    check_cells()
    a, m, rows, _ = table(HARD)
    require(m == 8 and len(rows) == 26, "hard case")
    check_barrier(a, rows)
    check_support(rows)
    S = (1, 2, 3, 4, 5, 6, 10, 13)
    require(set(S) <= set(map(abs, LAW)), "same sampled support")
    check_move(1, S, (133, 21, 16, 19, 27, 40, 32, 11))
    check_move(1, (1, 2, 3, 34), (6, 4, 1, 15))
    check_move(3, (4, 9, 102), (17, 5, 28))
