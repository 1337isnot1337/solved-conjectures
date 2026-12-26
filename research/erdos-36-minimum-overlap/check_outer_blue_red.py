"""Exact author checks for outer-blue-red.md."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_both_signs import directions
from check_cyclic_propagation import polynomial
from check_end_depths import moved_peak
from check_monotone_runs import data
from check_propagating_changes import endpoints, radius, solve
from check_real_exchange_cutoff import exchange, require, slope

DEEP = "1100100100000000111111111001001110"
BOTH = "1100000100000011111110011010111100"
LAYER = "11000001001101111010"
SINGLE = "100100010000011111111010010110"


def signal(a, T, j):
    return sum(
        x * a[i + j]
        if x > 0 and i + j < len(a)
        else -x * (1 - a[i - j])
        if x < 0 and i >= j
        else 0
        for i, x in enumerate(T)
    )


def combine(a, w):
    z = [0] * len(a)
    for s, t in w.items():
        for i, x in enumerate(exchange(a, s)):
            z[i] += t * x
    return z


def verify(a, K, h, S, T, stats, example=False, weights=None):
    theta = 3
    step = 2 * theta + 1
    bound = max(radius(-j, K) for j in S) + 1
    path = {1: combine(a, {s: Fraction(1, 16 ** (s - 1)) for s in range(1, h + 1)})}
    path[theta] = T
    for s in range(h + 1, bound + 1):
        path[(s - h) * step] = exchange(a, s)
    require(
        all(x * (1 - 2 * u) >= 0 for x, u in zip(T, a, strict=True)) and sum(T) == 0,
        "transfer",
    )
    lead = {}
    for k in K:
        poly = polynomial(a, path, k)
        require(poly and poly[min(poly)] < 0, ("leading", a, k, poly))
        lead[k] = min(poly), poly[min(poly)]
    stats["contacts"] += len(K)
    stats["beyond transfer"] += sum(d > theta for d, v in lead.values())
    if not example:
        return
    require(endpoints(a, K), "all cells covered")
    N = len(a)
    cols = [exchange(a, s) for s in range(1, N)]
    _, piv = solve(cols, [0] * N)
    rank = len(piv)
    x, _ = directions(a)
    _, aug = solve(cols + [x], [0] * N)
    single = [
        s for s, row in enumerate(cols, 1) if all(slope(a, k, row) < 0 for k in K)
    ]
    require(
        combine(a, weights) == T and all(q >= 0 for q in weights.values()),
        "ordinary transfer",
    )
    scale = 16
    top = max(d for d, y in lead.values())
    den = scale ** (top + h - 1)
    W = Counter()
    for s in range(1, bound + 1):
        deg = 1 if s <= h else (s - h) * step
        if deg <= top:
            W[s] += den // scale ** (deg + (s - 1 if s <= h else 0))
    for s, t in weights.items():
        if theta <= top:
            W[s] += t * (den // scale**theta)
    moved = combine(a, W)
    require(min(W.values()) >= 0, "weights")
    for i, x in enumerate(moved):
        require(
            x == sum((den // scale**k) * u[i] for k, u in path.items() if k <= top),
            "profile equality",
        )
    value, at = moved_peak([x * den + y for x, y in zip(a, moved, strict=True)], den)
    require(value < Fraction(2 * data(a)[1], N), "full real peak")
    require(len(aug) == rank + 1 and not single, "comparison")
    if a == list(map(int, DEEP)):
        require(
            lead[-12] == (10, -1)
            and lead[-11] == (14, -1)
            and rank == 32
            and at == [-11],
            "deep example",
        )
    if a == list(map(int, BOTH)):
        require(lead[-11] == (4, Fraction(-17, 8)) and rank == 31, "short products")
    if a == list(map(int, LAYER)):
        require(sorted(weights) == [13, 14, 15] and rank == 18, "several distances")
    if a == list(map(int, SINGLE)):
        require(lead[-10] == (8, -1) and rank == 28, "isolated positive")
    print(
        N,
        K,
        "rank",
        rank,
        len(aug),
        "single",
        single,
        "weights",
        weights,
        "at",
        at,
        "late",
        {k: v for k, v in lead.items() if v[0] >= theta},
    )


def inspect(a, stats, example=False):
    e = len(a) - 1
    l = a.index(0)
    r = a[::-1].index(1)
    D = e - l - r
    h = min(l, r)
    c, _, K = data(a)
    S = {-k: radius(k, K) for k in K if k < 0 and radius(k, K) >= 2 * h}
    if not S:
        require(not example, "no remaining interval")
        return
    stats["long negative"] += 1
    warm = {1: combine(a, {s: 16 ** (h - s) for s in range(1, h + 1)})}
    for k in K:
        poly = polynomial(a, warm, k)
        if k > 0 and (not poly or poly[min(poly)] >= 0):
            require(not example, "initial condition")
            return
        if k < 0:
            require(
                (not poly) == (-k in S) and (not poly or poly[min(poly)] < 0),
                "initial negative",
            )
    stats["initial"] += 1
    stats["isolated positive"] += int(not any(k > 0 and k + 1 in K for k in K))
    z = [0] * len(a)
    z[l] = 1
    z[e - r] = -1
    verify(a, K, h, S, z, stats)
    width = min(min(j - v for j, v in S.items()) - 1, e - max(S) - max(l, r))
    if not c[D]:
        w = {D: 1}
        require(exchange(a, D) == z, "one column")
        kind = "single column"
    else:
        w = {s: 1 for s in range(D - width, D + 1) if not c[s] and c[-s]}
        kind = "two endpoints"
    T = combine(a, w)
    for i, x in enumerate(T):
        if x > 0:
            require(l <= i <= l + width and not a[i], "blue support")
        if x < 0:
            require(e - r - width <= i <= e - r and a[i], "red support")
    if not (T[l] and T[e - r]):
        kind = "signal only"
        for j, v in S.items():
            for t in range(v - h + 1):
                if signal(a, T, j + t) or signal(a, T, j - t):
                    break
                if signal(a, z, j + t) or signal(a, z, j - t):
                    require(not example, "signal condition")
                    stats["other"] += 1
                    return
    stats[kind] += 1
    stats["covered"] += int(endpoints(a, K))
    stats["positive ties"] += int(any(k > 0 and k + 1 in K for k in K))
    verify(a, K, h, S, T, Counter(), example, w)


def main():
    for word in (DEEP, BOTH, LAYER, SINGLE):
        a = list(map(int, word))
        require(2 * sum(a) == len(a), "balance")
        inspect(a, Counter(), True)
    stats = Counter()
    for n in range(2, 11):
        for xs in combinations(range(1, 2 * n - 1), n - 1):
            a = [0] * (2 * n)
            for i in (0, *xs):
                a[i] = 1
            stats["words"] += 1
            inspect(a, stats)
    print(dict(stats))


if __name__ == "__main__":
    main()
