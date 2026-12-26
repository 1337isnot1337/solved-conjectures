"""Exact calculations for strip-widths.md, including the sparse four-distance move."""

import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, pairwise, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_real_exchange_cutoff import corr, exchange, require, slope
from check_shrinking_strips import A, K, L, check_example, repeat


def check_word():
    check_example()
    counts = {k: corr(A, [1 - i for i in A], k) for k in range(-L, L + 1)}
    jumps = [r - l for l, r in pairwise(A)]
    total = [20 - counts[k - 1] - counts[k + 1] for k in K]
    near = [10 - max(counts[k - 1], counts[k + 1]) for k in K]
    terms = [corr(jumps, jumps, k) for k in K]
    require(total == [2, 1, 1, 1, 2, 1, 0, 0, 0, 0, 1], "total deficits")
    require(near == [int(k == 5) for k in K], "isolated")
    require(terms == [-2, -1, -1, -1, -1, -2, -1, 2, -1, 1, -1], "jumps")
    for j, values in enumerate([(-3, 2), (1, 2), (2, -1)], 1):
        require(tuple(slope(A, k, exchange(A, j)) for k in [5, 9]) == values, "pair")
    rows = 0
    for n, h in [(5, 4), (1, 1), (79, 66)]:
        a = repeat(A, n)
        v = exchange(a, 2 * n + h)
        for k in K:
            for t in [0, n - h, h] if k + 1 in K else [0]:
                value = slope(a, k * n + t, v)
                if k == 5:
                    require(value == n + h, "isolated slope")
                elif k == 9 and t == 0:
                    require(value == 2 * n - 3 * h, "interior slope")
                else:
                    require(value < 0 or (value == 0 and k == 9 and n == 5), "sign")
                if k == 11 and t == 0:
                    require(value == -2 * n - 4 * h, "second interior")
                rows += 1
    return rows


def offsets(f, unit):
    odd = f[::-1] + [-x for x in f]
    for u in range(2 * len(f) + 1):
        z = unit * sum(f[u:])
        yield z, z - corr(odd, odd, u)


def check_profiles():
    # Compare the threshold estimate to direct correlations, including
    # endpoints at repeated heights and both one-sided choices of the cut.
    checks = 0
    for n in range(1, 6):
        for heights in combinations_with_replacement(range(10), n):
            f = list(reversed(heights))
            values = list(offsets(f, 9))
            for j in range(n + 1):
                for p in range(f[j] if j < n else 0, (f[j - 1] if j else 9) + 1):
                    z, m = values[j]
                    require(9 * m >= 9 * j * p**2 + (9 - 2 * p) * z, "height cut")
                    checks += 1
    shape = list(offsets([410, 327, 246], 1000))
    require(
        [m for z, m in shape] == [311910, 312076, 312420, 308649, 160884, 60516, 0], "M"
    )
    require(
        min(2 * z + m + 10**6 * j for j, (z, m) in enumerate(shape)) == 2277910, "gain"
    )
    require(2 * 312420 * 79 < 40 * 1238000, "9")
    require(2277910 * 79 > 145 * 1238000, "5")
    return checks


def check_polynomials():
    # Identities have degree at most three in each input. Use four distinct
    # arguments per variable in both pieces, without imposing a relation on c.
    checked = 0
    for q, s, c in product([F(i, 4) for i in range(4)], range(5), [5, 6, 7, 8]):
        for h in [s, 1]:
            a = 1 + s * q
            b = 1 + s * q**2
            v = b - h * (1 - q) ** 2
            d = 1 - 2 * q * (s * q + h * (1 - q))
            e = 2 * b * ((c - 1) * q * s - 2 * a) + (c - 3) * a * d
            g = 2 * b * q * s + (c * q * s - 3 * a) * v + 3 * a * d
            e1 = 2 * (c - 3) * q**3 - 2 * (c - 1) * q**2 + (c - 3) * q + c - 7
            g1 = 2 * (c - 6) * q**2 + 2 * q**3 - 7 * q + 3
            if h == s:
                require(
                    e
                    == (1 - s) * (c - 7)
                    + s * e1
                    + 2 * (c - 3) * q**2 * (1 - q) * s * (1 - s),
                    "E below",
                )
                require(g == s * ((1 - s) * (3 + (c - 10) * q) + s * g1), "G below")
            else:
                v = s - 1
                require(
                    e == e1 + v * q * ((c - 3) * (2 * (q - 1) ** 2 + 1) - 4 * q),
                    "E above",
                )
                require(
                    g
                    == g1
                    + v * q * ((c - 5) * q**2 + (2 * c - 21) * q + 5)
                    + v**2 * (c - 7) * q**3,
                    "G above",
                )
            checked += 1
    return checked


def four_distances():
    # Length units 1/q and height units 1/den. The overlap has second
    # derivative -[df, db], supported on differences of color jumps.
    q = 79000
    den = 1000 * q
    board = q * L
    weights = [(1, 83 * q), (2, 81 * q), (3, 246 * q), (224000, 1238)]
    cuts = sorted(
        {
            i * q + s
            for i in range(L + 1)
            for j, _ in weights
            for s in [0, j, -j]
            if 0 <= i * q + s <= board
        }
    )
    r = b = total = 0
    red, blue = {}, {}
    for lo, hi in pairwise(cuts):
        x = A[lo // q]
        y = x * den + sum(
            w * (A[t // q] - x)
            for j, w in weights
            for t in [lo - j, lo + j]
            if 0 <= t < board
        )
        require(0 <= y <= den, "box")
        total += y * (hi - lo)
        red[lo] = y - r
        blue[lo] = den - y - b
        r, b = y, den - y
    red[board], blue[board] = -r, -b
    require(2 * total == den * board, "balance")
    jumps = defaultdict(int)
    for i, x in red.items():
        for j, y in blue.items():
            jumps[j - i] -= x * y
    pos, value, delta, best = -board, 0, 0, 0
    for lag, step in sorted(jumps.items()):
        value += (lag - pos) * delta
        if value > best:
            best, where = value, lag
        delta += step
        pos = lag
    require(value == delta == 0, "end of overlap")
    require(best < 10 * den**2 * q, "peak")
    result = F(where, q), 10 - F(best, den**2 * q)
    require(
        result == (F(355501, 39500), F(97453177259, 3851867187500000000)), "peak data"
    )
    return result


def check_terminal():
    # At every maximizing knot compare the replacement slope against
    # the joint estimate or the larger of the two available tails.
    counts = [0, 0, 0, 0]
    for n in range(1, 8):
        size = 2 * n
        for red in combinations(range(1, size - 1), n - 1):
            a = [1] + [int(i in red) for i in range(1, size - 1)] + [0]
            if any(a[:i] == a[-i:] for i in range(1, size)):
                continue
            blue = [1 - x for x in a]
            row = [corr(a, blue, k) for k in range(-size, size + 1)]
            peak = max(row)
            unit, last = exchange(a, 1), exchange(a, size - 1)
            for i, value in enumerate(row):
                if value != peak:
                    continue
                k = i - size
                eps = 1 if k > 0 else -1
                j = abs(k)
                inward = a[j - 1] - a[size - j] - eps
                outward = a[j] - a[size - 1 - j] - eps
                delta = inward - outward
                deficit = 2 * peak - row[i - 1] - row[i + 1]
                g = slope(a, k, unit)
                require(outward == slope(a, k, last), "native terminal")
                require(g == (delta if k > 0 else 0) - 2 * deficit, "unit")
                bound = min if deficit else max
                require(outward + g <= bound(outward, inward), "replacement")
                counts[0] += 1
                counts[1] += int(deficit == 0)
                counts[2] += int(g > 0)
                counts[3] += int(delta < 0 and row[i + eps] < peak)
    require(all(counts), "nonvacuous terminal cases")
    return counts


def check_all_ranges():
    # Combine both widths on every available null side, in sixteenths.
    # The signs are deliberately asymmetric between the two directions.
    checks = joint = activity = 0
    for n in range(1, 5):
        for red in combinations(range(2 * n), n):
            a = [int(i in red) for i in range(2 * n)]
            size = len(a)
            f = repeat(a, 16)
            cols = [exchange(a, j) for j in range(size + 1)]
            pairs = [
                (j, e)
                for j in range(1, size + 1)
                for e in [-1, 1]
                if not any(cols[j]) and 0 <= j + e <= size and any(cols[j + e])
            ]
            v = [x + 2 * y for x, y in zip(exchange(f, 1), exchange(f, 2), strict=True)]
            w = [0] * len(f)
            traces = []
            for j, e in pairs:
                u = exchange(f, 16 * j + e)
                z = exchange(f, 16 * j + 2 * e)
                for i, (x, y) in enumerate(zip(u, z, strict=True)):
                    w[i] += (2 + e) * x + y
                for i, x in enumerate(u):
                    if x:
                        traces.append(((i + 1) // 16, x, 4 + e))
            if not pairs:
                continue
            active = {i for i, x, c in traces}
            den = 4 * size + 10
            total = [x + y for x, y in zip(v, w, strict=True)]
            require(
                all(0 <= den * z + y <= den for z, y in zip(f, total, strict=True)),
                "joint box",
            )
            singled = (
                pairs == [(size, -1)]
                and a[0] == 1
                and not any(not any(cols[j]) for j in range(1, size))
            )

            def bit(i, blue, a=a, size=size):
                return (a[i] ^ blue) if 0 <= i < size else 0

            def ends(i, blue, active=active, bit=bit):
                if i in active:
                    return (0, 1)
                return bit(i - 1, blue), bit(i, blue)

            for k in range(1 - size, size):
                if k == 0:
                    continue
                bound = sum(
                    c * min(x * (b - r) for b in ends(i + k, 1) for r in ends(i - k, 0))
                    for i, x, c in traces
                )
                for h in range(-4, 5):
                    lag = 16 * k + h
                    value = (
                        den * slope(f, lag, w)
                        - corr(total, total, lag)
                        + corr(v, v, lag)
                    )
                    require(value >= den * bound, "full range")
                    checks += 1
                    activity += int(value != 0)
                    if abs(h) == 4:
                        tail = sum(
                            c
                            * x
                            * (bit(i + k - int(h < 0), 1) - bit(i - k - int(h > 0), 0))
                            for i, x, c in traces
                        )
                        require(value == den * tail, "tail")
                    if singled:
                        j = abs(k)
                        eps = 1 if k > 0 else -1
                        left = a[j - 1] - a[size - j]
                        right = a[j] - a[size - 1 - j]
                        require(
                            value >= 3 * den * (min(left, right) - eps), "joint bound"
                        )
                        if abs(h) == 4:
                            require(
                                value
                                == 3 * den * ((right if h * eps > 0 else left) - eps),
                                "joint tail",
                            )
                        if k > 0:
                            jumps = [r - l for l, r in pairwise(a)]
                            require(
                                corr(jumps, jumps, k)
                                + (
                                    2 * corr(a, [1 - i for i in a], k)
                                    - corr(a, [1 - i for i in a], k + 1)
                                    - corr(a, [1 - i for i in a], k - 1)
                                )
                                == left - right,
                                "boundary",
                            )
                        joint += 1
    require(activity > 0 and joint > 0, "active null strips")
    return checks, joint, activity


if __name__ == "__main__":
    print(
        "Terminal knots, interiors, positive unit slopes, violations of (12):",
        *check_terminal(),
    )
    print("Full range, joint, nonzero:", *check_all_ranges())
    print("Fixed-distance slopes:", check_word())
    print("Height-cut comparisons:", check_profiles())
    print("Two-width identities:", check_polynomials())
    print("Peak lag and drop:", *four_distances())
