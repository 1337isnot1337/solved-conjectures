"""Exact local inequalities and half-grid exchanges for one-color.md."""

import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_adjacent_contacts import dot, midpoint_row, odd_column
from check_jump_distances import rank
from check_monotone_runs import data
from check_propagating_changes import endpoints, solve
from check_real_exchange_cutoff import corr, exchange, require, slope


def chain(word):
    r = word.count("1")
    b = len(word) - r
    m = word.count("10")
    h = word.count("01")
    same = len(word) - 1 - m - h
    v = sum(len(run) // 2 for run in word.split("1"))
    return r, b, m, h, same, v


def chains():
    checks = 0
    for size in range(2, 6):
        short, long = [], []
        for bits in product("01", repeat=size):
            r, b, m, h, same, v = chain("".join(bits))
            if size <= 4:
                short.append(11 * v - b - 4 * same + 3 * r)
            if size >= 4:
                long.append(23 * v - 6 * b + 4 * r - 4 * same + 6 * m + 2 * h)
        if short:
            require(min(short) == (2 if size == 2 else 0), "short chains")
        if long:
            require(min(long) == 0, "long chains")
        checks += len(short) + len(long)
    # A tight formal collection for the local relaxation.
    words = ["0110"] * 4 + ["00000"] + ["01110"] * 5
    require(
        tuple(map(sum, zip(*(chain(w) for w in words)))) == (23, 23, 9, 9, 18, 2),
        "chain totals",
    )
    require(checks == 76, "chain checks")
    print(checks, "short-chain inequalities")


def counts():
    checks = 0
    for n in range(1, 81):
        for m in range((3 * n + 7) // 8, n // 2 + 1):
            for f in range(n + 1):
                for g in range(f, n + 1):
                    if 2 * m * f > n * (3 * m - n) and 2 * m * (f + g) > n * (
                        4 * m - n
                    ):
                        continue
                    # Twice each clipped fixed count. Equality at the cap uses all cells.
                    u, v = min(2 * f, n), min(2 * g, n)
                    score = (u - 2 * m) * (2 * n - v) + (v - 2 * m) * (2 * n - u)
                    require(score < 0 or (score == 0 and v == n), "count implication")
                    checks += 1
    print(checks, "count implications through n=80")


def verify_exchange(a, d, x, power, peak, lag, margin):
    # Uniform complementary reserve minus the signed half-grid coefficients.
    z = [t for t in a for _ in range(2)]
    u = [q for t in d for q in (t - abs(t), t + abs(t))]
    w = [t for t in x for _ in range(2)]
    cols = [exchange(z, j) for j in range(1, len(z))]
    c, _ = solve(cols, u)
    h, _ = solve(cols, w)
    r = 2**power
    scale = r**3
    n = sum(z)
    weights = [(scale - n * (r * r * y + v)) / (n * scale) for y, v in zip(c, h)]
    require(min(weights) >= 0, "nonnegative ordinary weights")
    new = [scale * (t + dot(row, weights)) for t, row in zip(z, zip(*cols))]
    require(
        new == [scale * (1 - t) - r * r * y - v for t, y, v in zip(z, u, w)],
        "complement",
    )
    require(
        min(new) >= 0 and max(new) <= scale and sum(new) == n * scale, "balanced box"
    )
    comp = [scale - t for t in new]
    values = {k: corr(new, comp, k) for k in range(-len(z), len(z) + 1)}
    top = max(values.values())
    require([k for k in values if values[k] == top] == [-2 * lag], "reflected maximum")
    drop = 2 * peak * scale**2 - top
    require(drop == margin and drop > 0, "full real drop")
    print("decrease", drop, "/", 2 * scale**2)


def example(word, d, uniform):
    a = list(map(int, word))
    size = len(a)
    n = sum(a)
    _, m, peaks = data(a)
    require((size, n, m) == (26, 13, 6) and endpoints(a, peaks), "board and coverage")
    sig = [1 - 2 * t for t in a]
    y = list(map(abs, d))
    require(sum(d) == 0 and [t * s for t, s in zip(d, sig)] == y, "inward mean")
    even = [exchange(a, j) for j in range(1, size)]
    odd = [odd_column(a, j) for j in range(1, size)]
    dim = 24 if uniform else 25
    require(
        rank(even) == rank(even + [d]) == rank(odd) == rank(odd + [y]) == dim, "spans"
    )
    f, g = [sum(t == 0 and r == color for t, r in zip(d, a)) for color in (0, 1)]
    require(f + g > m, "old count insufficient")
    transfer = [n * int(t != 0 and r == 0) - (n - f) * r for t, r in zip(d, a)]
    require(rank(even + [transfer]) == 25, "transfer rank")
    slopes = {k: slope(a, k, d) for k in peaks}
    require(max(slopes.values()) == 0, "weak slopes")
    zero = [k for k in peaks if not slopes[k]]
    left = [k for k in zero if corr(d, d, k) + corr(y, y, k) == 0]
    mid = [
        slopes[k] + slopes[k + 1] + dot(midpoint_row(a, k), y)
        for k in peaks
        if k + 1 in peaks
    ]
    require(max(mid) < 0, "all tied midpoints fall")
    print(word, "fixed", f, g, "zero", zero, "remaining", left)
    if uniform:
        require((f, g) == (1, 10) and 23 * f < 2 * n, "first test")
        require(zero == left == [-8] and slope(a, -8, sig) == -6, "first correction")
        verify_exchange(a, d, sig, 14, m, -8, 52772800036852)
    else:
        require((f, g) == (5, 9) and 2 * m * f < n * (3 * m - n), "second test")
        require(
            [k for k in peaks if slope(a, k, even[0]) > 0] == [2, 3, 5], "unit slopes"
        )
        require(zero == [-10, -8, -7, -6, 1] and left == [-10, 1], "second survivors")
        require([slope(a, k, sig) for k in left] == [-8, 2], "uniform fails")
        require(
            [slope(a, k, transfer) for k in left] == [-63, -18], "second correction"
        )
        verify_exchange(a, d, transfer, 10, m, 1, 38507904048)


if __name__ == "__main__":
    chains()
    counts()
    example(
        "10010000111111101100000110",
        [
            -10,
            2,
            1,
            0,
            2,
            1,
            1,
            1,
            0,
            0,
            0,
            0,
            -3,
            0,
            0,
            0,
            0,
            0,
            1,
            1,
            2,
            1,
            8,
            0,
            -9,
            1,
        ],
        True,
    )
    example(
        "11000000110111110110101000",
        [
            0,
            -4,
            1,
            0,
            0,
            1,
            0,
            1,
            0,
            0,
            1,
            0,
            -1,
            0,
            -1,
            0,
            1,
            0,
            -2,
            1,
            0,
            0,
            0,
            1,
            0,
            1,
        ],
        False,
    )
