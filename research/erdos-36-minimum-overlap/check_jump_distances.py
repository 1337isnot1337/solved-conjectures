"""Direct integer replays for jump-distances.md. No numerical solver needed."""

import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_adjacent_contacts import dot, midpoint_row, odd_column
from check_monotone_runs import data
from check_propagating_changes import endpoints, solve
from check_real_exchange_cutoff import corr, exchange, require, slope
from check_surviving_magnitudes import extend


def rank(cols):
    # The columns passed here are native integer vectors.
    return len(extend([], cols))


def rounds(a, counts, m, peaks):
    n = len(a)
    current = list(peaks)
    mobile = set()
    jumps = [0] + [a[i] - a[i - 1] for i in range(1, n)]
    history = []
    for s in range(1, n):
        col = exchange(a, s)
        fwd = [a[i + s] - a[i] if i + s < n else 0 for i in range(n)]
        mobile.update(i for i, x in enumerate(col) if x)
        later, by_slope, by_pair = [], [], []
        for k in current:
            j = abs(k)
            value = slope(a, k, col)
            if s == 1 and value > 0:
                return []
            require(s <= j and s <= n - j and value <= 0, "weak slope at next distance")
            loss = 2 * m - counts[k - s] - counts[k + s]
            require(value == corr(fwd, fwd, k) - loss, "forward identity")
            if s > 1:
                r = s - 1
                # Look directly for jumps, including at the board ends of
                # the two sampled strings. Do not use signed sums for absence.
                for i in range(1, n):
                    if jumps[i]:
                        for g in range(j - r, j + r + 1):
                            if i + g < n and jumps[i + g]:
                                require(
                                    abs(g - j) == r and jumps[i] == jumps[i + g],
                                    "nearest jumps",
                                )
                outer = corr(jumps, jumps, j - r) + corr(jumps, jumps, j + r)
                require(0 <= corr(fwd, fwd, k) <= outer <= loss, "outer bounds")
            if value < 0:
                by_slope.append(k)
            elif any(i + j in mobile and a[i] == a[i + j] for i in mobile):
                by_pair.append(k)
            else:
                require(not loss, "unresolved exit")
                later.append(k)
        history.append((by_slope, by_pair, later))
        current = later
        if not current:
            return history
    raise ValueError("no exit")


def small():
    total = weak = visits = multi = longest = 0
    for n in range(1, 10):
        for red in combinations(range(1, 2 * n), n - 1):
            a = [int(i == 0 or i in red) for i in range(2 * n)]
            counts, m, peaks = data(a)
            total += 1
            log = rounds(a, counts, m, peaks)
            if log:
                weak += 1
                multi += len(log) > 1
                longest = max(longest, len(log))
                visits += sum(len(x) + len(y) + len(z) for x, y, z in log)
    print("through 18", total, weak, visits, multi, longest)
    require(
        (total, weak, visits, multi, longest) == (33098, 31542, 67474, 64, 3),
        "sample counts",
    )


def native(word):
    a = list(map(int, word))
    count, m, k = data(a)
    require(2 * sum(a) == len(a) and endpoints(a, k), "balance and coverage")
    log = rounds(a, count, m, k)
    even = [exchange(a, j) for j in range(1, len(a))]
    odd = [odd_column(a, j) for j in range(1, len(a))]
    sig = [1 - 2 * x for x in a]
    require(
        rank(odd + [[s * v for s, v in zip(sig, even[0])]]) > rank(odd),
        "missing odd direction",
    )
    print(len(a), "cells", m, k, log, "ranks", rank(even), rank(odd))
    return a, even, odd, sig, k, log


def real_replay(a, first, second, b, expected):
    # Signed expansion of t*first + t**2*second on a half-cell grid.
    z = [x for x in a for _ in range(2)]
    L = len(z)
    n = L // 2
    cols = [exchange(z, s) for s in range(1, L)]
    x, _ = solve(cols, first)
    y, _ = solve(cols, second)
    scale = b**2
    weights = [(scale - n * b * u - n * v) / (scale * n) for u, v in zip(x, y)]
    require(min(weights) >= 0, "ordinary weights")
    new = [
        z[i] * scale + sum(v * w for v, w in zip(row, weights)) * scale
        for i, row in enumerate(zip(*cols))
    ]
    require(
        new == [(1 - h) * scale - b * u - v for h, u, v in zip(z, first, second)],
        "complement",
    )
    require(
        min(new) >= 0 and max(new) <= scale and sum(new) == n * scale, "balanced box"
    )
    old, m, _ = data(z)
    c = [corr(new, [scale - v for v in new], k) for k in old]
    drop = m * scale**2 - max(c)
    require(drop > 0 and drop == expected, "full peak")
    print("grid", L, "drop numerator", drop, "denominator", 2 * scale**2)


def twenty():
    a, even, odd, _, k, log = native("10000001111101111000")
    require(
        (rank(even), rank(odd)) == (17, 18)
        and k == [-10, -9, -8, -7, -6, -5, -4, 3, 4],
        "20 data",
    )
    require(
        log[0][1:] == ([-9, -7, -6, -5], [-8]) and log[1] == ([], [-8], []), "20 rounds"
    )
    v = even[0]
    f = [i for i, x in enumerate(v) if x]
    require(f == [0, 1, 6, 7, 11, 12, 13, 16, 17], "first cells")
    u = [0] * 20
    for i, x in zip(f, [0, 1, 1, 0, 0, 1, 1, 1, -1], strict=True):
        u[i] = x
    solve(odd, u)
    require(all(midpoint_row(a, j)[i] == 0 for j in [-9, -8] for i in f), "flat rows")
    first = [2 * x + q * y for x, y in zip(v, u) for q in (-1, 1)]
    second = [x for x in even[1] for _ in range(2)]
    z = [x for x in a for _ in range(2)]
    changes = {}
    for j in data(z)[2]:
        c = [
            slope(z, j, first),
            slope(z, j, second) - corr(first, first, j),
            -corr(first, second, j) - corr(second, first, j),
            -corr(second, second, j),
        ]
        h = next(h for h, x in enumerate(c) if x)
        require(c[h] < 0, "strict leading term")
        if h:
            changes[j] = (h + 1, c[h])
    require(
        all((v * s >= 0) for v, s in zip(first, (1 - 2 * t for t in z))), "box signs"
    )
    require(
        changes
        == {
            -18: (2, -12),
            -17: (2, -8),
            -16: (3, -4),
            -15: (2, -2),
            -14: (3, -4),
            -12: (3, -12),
            -10: (2, -12),
        },
        "table",
    )
    print("late changes", changes)
    require(
        {j: v for j, v in changes.items() if v[0] >= 3}
        == {-16: (3, -4), -14: (3, -4), -12: (3, -12)},
        "cubic",
    )
    require([slope(a, j, even[1]) for j in (-7, -6)] == [1, 1], "second slopes")
    real_replay(a, first, second, 512, 2048)


def twenty_four():
    a, even, odd, sig, k, log = native("111111110101100100000000")
    require(
        (rank(even), rank(odd)) == (22, 22) and k == [7, 8, 10, 11, 12, 13, 14, 16],
        "24 data",
    )
    require(
        [p for _, p, _ in log] == [[8], [], []]
        and [t for _, _, t in log] == [[11, 12, 13], [12], []],
        "24 rounds",
    )
    d = [0] * 7 + [-1, 3, -6, 5, -1, -1, 1, 2, -5, 3] + [0] * 7
    u = [0] * 7 + [1, 1, -1, 0, 0, 1, 1, 0, 1, 0] + [0] * 7
    solve(even, d)
    solve(odd, u)
    solve(odd, [s * x for s, x in zip(sig, d)])
    solve(even, [s * x for s, x in zip(sig, u)])
    require(
        all(
            (x * s > 0 if y else x == z == 0) for x, y, z, s in zip(d, even[0], u, sig)
        ),
        "support",
    )
    require([slope(a, j, d) for j in k] == [-8, 0, -4, 0, 0, 0, -4, -4], "slopes")
    require([dot(midpoint_row(a, j), u) for j in [11, 12]] == [-1, -1], "edges")
    first = [x + q * y for x, y in zip(d, u) for q in (-1, 1)]
    # A separate direct realization can use the next two integer distances together.
    second = [x * 4 + y for x, y in zip(even[1], even[2]) for _ in range(2)]
    real_replay(a, first, second, 1024, 4194288)


if __name__ == "__main__":
    twenty()
    twenty_four()
    small()
