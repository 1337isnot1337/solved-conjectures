#!/usr/bin/env python3
"""Exact checks for the two dispersion bounds at the Erdős #36 threshold."""

import json
import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_prefix_imbalance as pr
from check_adjacent_contacts import dot, midpoint_row, odd_column
from check_plateau_exchanges import require
from check_shift_distribution import direction, word_data

CAP = F(381, 1000)
MEAN = F(11, 500)
CASES = (
    (F(0), F(128, 100), F(93, 100), F(1, 2)),
    (2 * CAP, F(133, 100), F(88, 100), F(1, 6)),
)


def dual_bound(rows, vec, dual):
    # The previous hat relaxation at a fixed upper cap, with exact residuals.
    resid = dict(vec)
    upper = F(0)
    last = -1
    for i, y in dual:
        require(type(i) is int and last < i < len(rows), "dual indices")
        require(type(y) is int and (y > 0 or i == len(rows) - 1), "dual multiplier")
        last = i
        row, rhs, den = rows[i]
        t = F(y, pr.SCALE * den)
        pr.add(resid, row, -t)
        upper += t * rhs
    for i in range(pr.COUNT):
        h, u, v = (resid.get(i + j * pr.COUNT, 0) for j in range(3))
        upper += CAP * (
            2 * max(u, 0) + 2 * max(v, 0) + max(0, abs(h) - abs(u) - abs(v))
        )
    return upper


def scalar(j, hat):
    # Nearest-node hat error and the entire range 1/CAP <= n/m <= 66/25.
    ratio = F(66, 25)
    lo = max(0, F(2 * j - 1, 2 * pr.N)) / CAP
    hi = min(1, F(2 * j + 1, 2 * pr.N)) * ratio
    ymax = (hat + F(13, 24 * pr.N)) * ratio
    require(lo <= hi and hat >= 0, "interval")
    for z, q, l, target in CASES:
        for y in (0, ymax):
            # ell times G minus each target is monic quadratic in x.
            for adjust in (False, True):

                def poly(x, z=z, q=q, l=l, target=target, y=y, adjust=adjust):
                    v = x - y
                    w = x + (1 + z) * y
                    cost = (4 * l + 2 * w) / 8 if adjust else l
                    return l * (2 - v - z * y) - w * (q - v) - target * cost

                stationary = (poly(-1) - poly(1)) / 4
                arg = min(hi, max(lo, stationary))
                require(poly(arg) > 0, ("scalar", j, z, y, adjust))


def check_caps():
    source = json.loads((HERE / "prefix-imbalance.json").read_text())
    require(pr.verify(source) == 297, "prefix source")
    seed = tuple(source[0])
    mid, high, mean, *hats = json.loads((HERE / "tied-intervals.json").read_text())
    for a, b, d in ((13, 27, mid), (27, 44, high)):
        require(dual_bound(pr.inequalities(seed, a, b), {}, d) < 0, "mean bin")
    rows = pr.inequalities(seed, 0, 13)
    vec = {i: F(w, pr.N) for i, w in enumerate(pr.WEIGHT)}
    require(dual_bound(rows, vec, mean) < 2 * MEAN, "mean")
    require(len(hats) == pr.COUNT, "hat count")
    for i, (u, pos, neg) in enumerate(hats):
        require(type(u) is int, "hat numerator")
        h = F(u, 10000)
        for sign, d in ((1, pos), (-1, neg)):
            require(dual_bound(rows, {i: sign}, d) < h, ("hat", i, sign))
        scalar(i, h)
    end = F(hats[-1][0], 10000) + F(1, 3 * pr.N)
    require(end < F(161, 1000), "half-board imbalance")
    for z, q, l, _ in CASES:
        require((2 + z * MEAN) * F(66, 25) - 4 <= q, "short constant")
        require(4 - (1 + F(161, 1000) + z * MEAN) * F(66, 25) >= l, "long constant")
    return 3 + 2 * len(hats)


def check_word(a):
    length = len(a)
    n = length // 2
    _, _, m, K, C, B = word_data(a)
    pref = [sum(a[:s]) - sum(a[length - s :]) for s in range(length + 1)]
    require(all(pref[s] == C(s) - C(-s) for s in range(length + 1)), "prefix")
    edges = {k: midpoint_row(a, k) for k in K if k + 1 in K}
    bs = {k: B(k) for k in K}
    sig = [1 - 2 * x for x in a]
    for k in K:
        require(
            dot(
                sig,
                [
                    ((1 - a[i + k]) if 0 <= i + k < length else 0)
                    - (a[i - k] if 0 <= i - k < length else 0)
                    for i in range(length)
                ],
            )
            == length - 4 * m - abs(k) + abs(pref[abs(k)]),
            "uniform",
        )
    count = 0
    acc = [0] * length
    for s in range(1, length):
        u = [
            x + y
            for x, y in zip(direction(a, s), direction(a, length - s), strict=True)
        ]
        diff = [
            x - y
            for x, y in zip(odd_column(a, s), odd_column(a, length - s), strict=True)
        ]
        twice = [2 * x + y for x, y in zip(acc, diff, strict=True)]
        acc = [x + y for x, y in zip(acc, diff, strict=True)]
        total = 0
        for i, val in enumerate(u):
            require(twice[i] == 2 * (total + pref[s]) + val, "cyclic primitive")
            total += val
        slopes = {k: bs[k][s] + bs[k][length - s] for k in K}
        for k, h in edges.items():
            require(
                dot(h, twice) + slopes[k] + slopes[k + 1] == 2 * pref[s] * sum(h),
                "edge transfer",
            )
        if s > n:
            continue
        for k in K:
            j = abs(k)
            eps = 1 if k > 0 else -1
            r = max(s - j, 0)
            loss = 2 * (C(k - s) + C(k + s) - 2 * m)
            bound = s - eps * pref[s] + r + eps * pref[r]
            require(slopes[k] <= loss + bound, "wrapped ends")
            cost = s - abs(pref[s]) + 2 * C(eps * (j - s)) + 2 * max(j - s, 0) + 4 * r
            require(slopes[k] <= cost - 2 * m, "short estimate")
            if j >= n:
                require(slopes[k] <= s + abs(pref[s]), "long estimate")
            count += 1
    return count


if __name__ == "__main__":
    print("New rational dual checks:", check_caps())
    tests = 0
    for n in range(1, 7):
        for red in combinations(range(2 * n), n):
            tests += check_word([int(i in red) for i in range(2 * n)])
    print("Contact and distance pairs through 12 cells:", tests)
