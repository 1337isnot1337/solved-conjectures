#!/usr/bin/env python3
"""Exact certificates for real exchange distances on a balanced 40-cell word."""

from fractions import Fraction as F

A = tuple(map(int, "0000011010010111111011101110111000010000"))
N = len(A)
K = (
    -16,
    -14,
    -13,
    -12,
    -11,
    -6,
    -5,
    -4,
    -3,
    -2,
    -1,
    1,
    2,
    3,
    4,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    13,
    14,
    16,
    17,
    18,
)
I = (-5, -3, 1, 2, 4, 6, 7, 8, 9, 10)
P = (
    334099125,
    227418122,
    1847878,
    131610371,
    320777006,
    505347114,
    703226821,
    996275534,
    1026938157,
    646637838,
)
D = 3582304316
U = 571884862
H = (
    1264348064,
    1183774192,
    728004747,
    315444861,
    1175234274,
    121488279,
    737092216,
    678144717,
    926671886,
)
SPLIT = ((1, 4, 11), (3, 3, 0), (5, 3, 0), (6, 0, 4), (7, 1, 3), (8, 2, 0))


def require(flag, name):
    if not flag:
        raise ValueError(name)


def corr(v, w, k):
    return sum(a * w[i + k] for i, a in enumerate(v) if 0 <= i + k < len(w))


def exchange(a, j):
    return [
        sum(a[t] - v for t in (i - j, i + j) if 0 <= t < len(a))
        for i, v in enumerate(a)
    ]


def slope(a, k, v):
    return corr(v, [1 - t for t in a], k) - corr(a, v, k)


def check_word():
    require(N == 40 and sum(A) == 20, "length and balance")
    counts = {k: corr(A, [1 - i for i in A], k) for k in range(-N, N + 1)}
    require(
        max(counts.values()) == 8
        and tuple(k for k, t in counts.items() if t == 8) == K,
        "contacts",
    )
    require(
        all(
            any(0 <= i + (2 * t - 1) * k < N and A[i + (2 * t - 1) * k] != t for k in K)
            for i, t in enumerate(A)
        ),
        "endpoints",
    )
    for denominator, weights, bound in (
        (22, (1, 1, 2, 2, 3), 3871),
        (13, (1,) * 6, 1347),
    ):
        f = [denominator * v for v in A]
        for j, w in enumerate(weights, 1):
            f = [a + w * b for a, b in zip(f, exchange(A, j))]
        require(
            min(f) >= 0 and max(f) <= denominator and sum(f) == 20 * denominator,
            "finite move",
        )
        c = [corr(f, [denominator - a for a in f], k) for k in range(-N, N + 1)]
        require(max(c) == bound < 8 * denominator**2, "finite peak")
        print("range", len(weights), "peak", F(bound, denominator**2))


def compressed_grid():
    # Red cell 35, offset in (1/12, 2/12). The grid includes both cut points.
    a = [t for t in A for _ in range(12)]
    distances = [i for i in range(1, 50) if i % 12 in (0, 1, 6, 11)]
    v = [exchange(a, j) for j in distances]
    w = [-x[35 * 12 + 1] for x in v]
    require(w == [0, 1] + [2] * 15, "red cell 35")
    rows = ((-4, 6), (7, 5), (10, 73), (11, 25), (12, 22), (13, 22))
    require(all(k in K and p > 0 for k, p in rows), "weighted contacts")
    b = [sum(c * slope(a, 12 * k, x) for k, c in rows) for x in v]
    require(min(b) >= 0, "weighted derivative")
    print("weighted linear coefficients", b)
    for i, x in enumerate(v):
        for j, y in enumerate(v):
            q = sum(c * (corr(x, y, 12 * k) + corr(y, x, 12 * k)) for k, c in rows)
            require(b[i] * w[j] + b[j] * w[i] >= q, "quadratic bound")
    print("finite through 49/12: all 289 coefficients nonnegative")


def dual():
    require(len(I) == len(P) and set(I) <= set(K) and min(P) > 0, "dual")
    values = [
        sum(p * slope(A, k, exchange(A, j)) for k, p in zip(I, P)) for j in range(N + 1)
    ]
    require(
        values[:10] == [0] * 10 and min(values[10:27]) > 0, "nonnegative through 26"
    )
    require(values[26:28] == [U, U - D] and 0 < 2 * U < D, "crossing")
    require(sum(values) > 0, "uniform exchange")
    print("critical radius", 26 + F(U, D))
    rows = (
        (-5, 3),
        (-4, 5),
        (-3, 3),
        (-2, 2),
        (-1, 1),
        (7, 9),
        (8, 14),
        (9, 15),
        (10, 15),
    )
    require(
        all(k in K and p > 0 for k, p in rows) and sum(p for _, p in rows) == 67,
        "strict witness",
    )
    strict = [
        sum(p * slope(A, k, exchange(A, j)) for k, p in rows) for j in range(N + 1)
    ]
    require(strict[0] == 0 and min(strict[1:26]) >= 1, "positive through 25")


def primal():
    # Distance ticks are 1/D, weight units are 1/(50D).
    weights = {j * D: 50 * h for j, h in enumerate(H, 1)}
    weights[26 * D + U] = 50 * D
    for j, l, r in SPLIT:
        for u, m in ((U, l), (D - U, r)):
            weights[j * D + u] = m * D
            weights[j * D] -= m * (D - u)
            weights[(j + 1) * D] -= m * u
    require(min(weights.values()) >= 0, "split budget")

    # Midpoints sampled at twice the tick resolution. Off-board neighbors
    # contribute zero to exchanges. Both colors vanish off board in the kernel.
    pieces = []
    for lo, hi in ((0, U), (U, D - U), (D - U, D)):
        for i, a in enumerate(A):
            z = 2 * i * D + lo + hi
            v = 0
            for d, m in weights.items():
                for t in (z - 2 * d, z + 2 * d):
                    if 0 <= t < 2 * N * D:
                        v += m * (A[t // (2 * D)] - a)
            pieces.append((z, (hi - lo) * v))
    require(sum(v for _, v in pieces) == 0, "balance")

    def value(shift):
        total = 0
        for z, v in pieces:
            j = (z + 2 * shift) // (2 * D)
            h = (z - 2 * shift) // (2 * D)
            total += v * ((1 - A[j] if 0 <= j < N else 0) - (A[h] if 0 <= h < N else 0))
        return total

    native = {k: value(k * D) for k in K}
    require(
        max(native.values()) == 0 and tuple(k for k in K if native[k] == 0) == I,
        "critical contacts",
    )
    interior = [value(k * D + r) for k in K if k + 1 in K for r in (U, D - U)]
    require(max(interior) < 0, "interior contacts")
    print("interior tests", len(interior), "largest slope", F(max(interior), 50 * D**2))
    v = [
        sum(row)
        for row in zip(
            *(
                exchange(A, j)
                for j in (1, 1, 1, 2, 3, 4, 5, 6, 7, 9, 27, 27, 27, 27, 27, 27)
            )
        )
    ]
    require(max(slope(A, k, v) for k in K) == -1, "strict integer correction")


if __name__ == "__main__":
    check_word()
    compressed_grid()
    dual()
    primal()
