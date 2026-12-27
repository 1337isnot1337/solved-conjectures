"""Finite replays of the transport argument and the 30-cell example."""

import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_adjacent_contacts import dot, midpoint_row, odd_column
from check_monotone_runs import data
from check_propagating_changes import endpoints, solve
from check_real_exchange_cutoff import corr, exchange, require, slope


def move(d, s):
    size = len(d)
    ret = [0] * size
    for i, t in enumerate(d):
        for z in (i - s, i + s):
            ret[z if 0 <= z < size else i] += t
    return ret


def pair(a, cells, j):
    return any(i + j in cells and a[i] == a[i + j] for i in cells)


def local():
    settings = charges = pairs = blocked = 0
    for size in range(4, 13):
        for tail in product((0, 1), repeat=size - 1):
            a = (1, *tail)
            changed = {i for i in range(1, size) if a[i] != a[i - 1]}
            near = set()
            for s in range(1, (size - 1) // 2 + 1):
                near.update(
                    i
                    for i in range(size)
                    if (i + s < size and a[i] != a[i + s])
                    or (i >= s and a[i] != a[i - s])
                )
                for j in range(s + 1, size - s):
                    if pair(a, near, j) or any(i + j in changed for i in changed):
                        continue
                    settings += 1
                    # Test the two boundary errors on every permitted single site.
                    strict = set()
                    for i in range(size):
                        if pair(a, near | {i}, j):
                            continue
                        h = [0] * size
                        h[i] = 1 - 2 * a[i]
                        u = move(h, s)
                        for k in (-j, j):
                            q = slope(a, k, u) - slope(a, k - s, h) - slope(a, k + s, h)
                            require(q <= 0, "transported slope")
                            if q < 0:
                                strict.add((i, k))
                            charges += 1
                    for b in (j - s, j + s):
                        for x in range(size - b):
                            y = x + b
                            cells = near | {x, y}
                            if a[x] != a[y] or pair(a, cells, j):
                                continue
                            # Sites reached from these two sources outside the old support.
                            landed = cells | {
                                t
                                for i in [x, y]
                                for t in [i - s, i + s]
                                if 0 <= t < size
                            }
                            if not pair(a, landed, j):
                                require(
                                    all(
                                        (x, k) in strict or (y, k) in strict
                                        for k in (-j, j)
                                    ),
                                    "lost pair",
                                )
                                blocked += 1
                            pairs += 1
    print(
        "settings, signed charges, pairs, strict boundary cases",
        settings,
        charges,
        pairs,
        blocked,
    )


def rank(columns):
    _, pivots = solve(columns, [0] * len(columns[0]))
    return len(pivots)


def example():
    a = list(map(int, "100100011111111110000100110000"))
    size = len(a)
    n = sum(a)
    _, m, K = data(a)
    require(n == 15 and m == 7 and endpoints(a, K), "peak and coverage")
    cols = [exchange(a, j) for j in range(1, size)]
    require(
        rank(cols) == rank([odd_column(a, j) for j in range(1, size)]) == 29, "ranks"
    )
    one, two = cols[:2]
    require([k for k in K if slope(a, k, one) > 0] == [13], "unit violation")
    h = [int(i == 17) - int(i == 7) for i in range(size)]
    d = [u + t for u, t in zip(one, h)]
    sig = [1 - 2 * r for r in a]
    require(sum(d) == 0 and all(x * y >= 0 for x, y in zip(d, sig)), "weak direction")
    M = {i for i, v in enumerate(d) if v}
    require(M == {i for i, v in enumerate(one) if v}, "jump support")
    require(max(slope(a, k, d) for k in K) == 0, "nonpositive")
    zero = [k for k in K if slope(a, k, d) == 0]
    require(zero == [4, 5, 11, 12, 13], "zero knots")
    require([k for k in zero if not pair(a, M, abs(k))] == [12], "only survivor")
    p = move(d, 1)
    require(
        slope(a, 12, two) == 1 and slope(a, 12, p) == 0, "distance two and transport"
    )
    q = [v + 5 * t for v, t in zip(p, d)]
    require(all(v * y >= 0 for v, y in zip(q, sig)) and q[5] * q[17] > 0, "new pair")
    require(not any(midpoint_row(a, 11)[i] for i in M), "vanishing row")
    v = [t + x for t, x in zip(d, h)]
    w = [t + 8 * x for t, x in zip(two, move(h, 1))]
    require(max(slope(a, k, v) for k in K) == 0, "first order")
    z = [k for k in K if slope(a, k, v) == 0]
    require(z == [4, 5, 11, 12], "second order knots")
    require(
        [slope(a, k, w) - 4 * corr(v, v, k) for k in z] == [-2, -1, -22, -3],
        "second order",
    )
    # Native rational weights for the complement of the improved profile.
    D = 65536
    u = [512 * y + t for y, t in zip(v, w)]
    y, _ = solve(cols, u)
    weights = [(D - n * r) / (n * D) for r in y]
    require(min(weights) >= 0, "nonnegative weights")
    red = [D * (c + dot(row, weights)) for row, c in zip(zip(*cols), a)]
    require(red == [D * (1 - t) - r for t, r in zip(a, u)], "exact exchange")
    require(min(red) >= 0 and max(red) <= D and sum(red) == n * D, "box and mass")
    blue = [D - t for t in red]
    counts = {k: corr(red, blue, k) for k in range(-size, size + 1)}
    top = max(counts.values())
    require(
        m * D**2 - top == 65546 and [k for k in counts if counts[k] == top] == [-5],
        "real peak by interpolation",
    )
    print("contacts", K, "drop", m * D**2 - top, "/", D**2)


if __name__ == "__main__":
    local()
    example()
