"""Exact author checks for propagating-changes.md."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_monotone_runs import data
from check_real_exchange_cutoff import corr, exchange, require, slope

ORDINARY = "101100100001111000000000000000000010111111111100011101010111101101011111000111111111111001111011100000000000000111100010101010"
UNEQUAL = "11111101111110001010000000001001000000001010100100011011111001101000010001111111111110"


def solve(columns, target):
    """Eliminate over the integers, then solve with free coefficients zero."""
    rows = [list(row) for row in zip(*columns, target, strict=True)]
    pivots = []
    for j in range(len(columns)):
        h = len(pivots)
        i = next((i for i in range(h, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[h], rows[i] = rows[i], rows[h]
        pivot = rows[h]
        for i in range(h + 1, len(rows)):
            row = rows[i]
            if not row[j]:
                continue
            tail = [
                pivot[j] * row[k] - row[j] * pivot[k] for k in range(j + 1, len(row))
            ]
            d = gcd(*tail) or 1
            row[j:] = [0] + [x // d for x in tail]
        pivots.append(j)
    x = [Fraction(0)] * len(columns)
    for row, j in reversed(list(zip(rows, pivots))):
        x[j] = (
            Fraction(row[-1]) - sum(row[k] * x[k] for k in range(j + 1, len(x)))
        ) / row[j]
    require(
        all(
            sum(y * w for y, w in zip(row, x)) == v
            for row, v in zip(zip(*columns), target)
        ),
        "representation",
    )
    return x, pivots


def endpoints(a, peaks):
    covered = set()
    for k in peaks:
        for i, t in enumerate(a):
            if t and 0 <= i + k < len(a) and not a[i + k]:
                covered.update([i, i + k])
    return len(covered) == len(a)


def radius(k, peaks):
    r = 0
    while k - r - 1 in peaks and k + r + 1 in peaks:
        r += 1
    return r


def check(a, stats, mode=""):
    size = len(a)
    n = size // 2
    require(sum(a) == n and a[0] and not a[-1], "orientation")
    z = [x + y - 1 for x, y in zip(a, a[::-1])]
    p = next((i for i, v in enumerate(z) if v), n)
    if p < 3 or p == n or z[p] != 1:
        require(not mode, "strip")
        return
    counts, m, peaks = data(a)
    peaks = set(peaks)
    if any(k + 1 in peaks and not {-k, -k - 1} <= peaks for k in peaks):
        require(not mode, "paired")
        return
    radii = {k: radius(k, peaks) for k in peaks}
    if any(a[j] < a[j + 1] for j, r in radii.items() if j > 0 and r >= p - 1):
        require(not mode, "deep direction")
        return
    last = max(radii.values()) + 1
    q = max(a.index(0), a[::-1].index(1))
    stats["unequal" if q > p else "equal"] += 1
    stats["contacts"] += len(peaks)
    steps = {}
    weights = {}
    right = [0] * (size - 2) + [-1, 1]
    gamma = right
    if mode == "ordinary":
        require(
            (n, m, p, q, last) == (63, 28, 3, 1, 7) and endpoints(a, peaks), "example"
        )
        require(
            peaks == {-35, -30, 3, 7} | {s * j for j in range(11, 24) for s in (1, -1)},
            "peaks",
        )
        require(a[11:23] == [1] * 4 + [0] * 8, "change")
        columns = [exchange(a, j) for j in range(1, size)]
        diff = [x - y for x, y in zip(right[::-1], right)]
        coeffs, pivots = solve(columns + [diff], right)
        require(len(pivots) == size - 1 and pivots[-1] == size - 1, "ranks")
        den = lcm(*(t.denominator for t in coeffs))
        scale = [int(t * den) for t in coeffs]
        gamma = [den * x - scale[-1] * y for x, y in zip(right, diff)]
        weights[4 * p - 2] = dict(enumerate(scale[:-1], 1))
        print("ranks", len(pivots) - 1, len(pivots), "left proportion", -coeffs[-1])
    else:
        den = 1
    if mode == "refined":
        require((size, p, q, last) == (258, 3, 18, 13), "refinement")
    if last >= p:
        steps[4 * p - 2] = gamma
    for s in range(1, last + 1):
        power = 4 * s + 1
        v = exchange(a, s)
        w = Counter({s: 1})
        if s > p and q > p:
            for i in range(s):
                v[-1 - i] += z[s - 1 - i] - z[i]
        elif s > p:
            w[size - s] += 1
            w[size - 1] -= sum(a[i] - a[-1 - i] for i in range(s))
            v = [
                sum(x * y for x, y in zip(row, w.values()))
                for row in zip(*(exchange(a, i) for i in w))
            ]
        steps[power] = [den * t for t in v]
        weights[power] = {i: den * x for i, x in w.items()}
    free = set()
    for power, v in sorted(steps.items()):
        require(sum(v) == 0, "mass")
        for i, x in enumerate(v):
            if x and i not in free:
                require(x * (1 - 2 * a[i]) > 0, "inward")
                free.add(i)
    leads = {}
    for k in peaks:
        coeff = Counter()
        for d, v in steps.items():
            coeff[d] += den * slope(a, k, v)
            for f, w in steps.items():
                coeff[d + f] -= corr(v, w, k)
        lead = min((d for d, x in coeff.items() if x), default=0)
        require(coeff[lead] < 0, ("leading term", k, lead))
        leads[k] = (lead, Fraction(coeff[lead], den**2))
    if not mode:
        return
    if mode == "ordinary":
        require(
            all(
                leads[k] == (23, -1) and slope(a, k, steps[25]) == den
                for k in (-17, 17)
            ),
            "propagation",
        )
    print(mode, "peak", m, "leading powers", Counter(d for d, x in leads.values()))
    # Common denominator at t = 1/16. Test all lags including noncontacts.
    base = 16 ** max(steps)
    unit = den * base
    change = [
        sum(v[i] * (base // 16**d) for d, v in steps.items()) for i in range(size)
    ]
    profile = [x * unit + y for x, y in zip(a, change)]
    if mode == "ordinary":
        result = [n * x * unit for x in a]
        for s, col in enumerate(columns, 1):
            w = unit - n * sum(
                row.get(s, 0) * (base // 16**d) for d, row in weights.items()
            )
            require(w >= 0, "nonnegative")
            result = [x + w * y for x, y in zip(result, col)]
        require(result == [n * (unit - t) for t in profile], "ordinary move")
        unit *= n
        profile = result
    require(
        min(profile) >= 0 and max(profile) <= unit and sum(profile) == n * unit, "box"
    )
    other = [unit - t for t in profile]
    require(max(corr(profile, other, k) for k in counts) < m * unit**2, "peak")


def main():
    stats = Counter()
    for n in range(4, 10):
        for red in combinations(range(1, 2 * n - 1), n - 1):
            a = [int(i == 0 or i in red) for i in range(2 * n)]
            check(a, stats)
    print(stats)
    check(list(map(int, ORDINARY)), Counter(), "ordinary")
    b = list(map(int, UNEQUAL))
    _, m, peaks = data(b)
    require(
        len(b) == 86 and endpoints(b, peaks) and b[8:16] == [1] * 5 + [0] * 3,
        "unequal word",
    )
    require(
        set(peaks)
        == {-34, -32, -25, 6} | {s * j for j in range(8, 17) for s in (1, -1)},
        "unequal peaks",
    )
    print("unrefined", m)
    check([x for x in b for _ in range(3)], Counter(), "refined")


if __name__ == "__main__":
    main()
