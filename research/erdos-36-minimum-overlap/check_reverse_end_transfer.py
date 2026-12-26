"""Exact author checks for reverse-end-transfer.md."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_both_signs import directions
from check_outer_blue_red import (
    combine,
    data,
    endpoints,
    exchange,
    moved_peak,
    polynomial,
    radius,
    require,
    slope,
    solve,
)


def orient(a):
    if a.index(0) < a[::-1].index(1):
        return [1 - x for x in reversed(a)]
    return a


def reverse(a, q, h):
    """Return signed ordinary coefficients and the claimed reversal."""
    L = len(a)
    e = L - 1
    d = (q // h) * h - 1
    if all(a[e - i] for i in range(h, d + 1)):
        kind = "single"
        z = [int((i + 1) % h == 0) for i in range(d + 1)]
        left = [d]
        right = [h - 1]
        mult = 2
    elif q == 2 * h:
        kind = "multiple"
        z = [a[e - d + i] if i < h else 1 for i in range(d + 1)]
        left = list(range(h, 2 * h))
        right = [i for i in range(d + 1) if z[i] and not a[e - i]]
        require(h - 1 in right and max(right) >= h and len(right) == h, "right")
        mult = 1
    else:
        return None
    T = [0] * L
    for i in left:
        T[i] += mult
    for i in right:
        T[e - i] -= mult
    z.append(0)
    signed = {e - i: mult * (z[i + 1] - z[i]) for i in range(d + 1)}
    require(combine(a, signed) == T, "long columns")
    return kind, signed, T


def inspect(word, stats, example=False):
    a = orient(word)
    L = len(a)
    require(2 * sum(a) == L and a[0] and not a[-1], "input")
    c, m, K = data(a)
    h = a[::-1].index(1)
    q = a.index(0)
    if not any(k < 0 and radius(k, K) >= 2 * h for k in K):
        require(not example, "short only")
        return
    stats["long"] += 1
    stats["long isolated"] += int(not any(k > 0 and k + 1 in K for k in K))
    # Subdivide each cell into halves.
    a = [x for y in a for x in (y, y)]
    L, h, q = 2 * L, 2 * h, 2 * q
    e = L - 1
    _, m2, K2 = data(a)
    require(
        m2 == 2 * m
        and set(K2) == {2 * k for k in K} | {2 * k + 1 for k in K if k + 1 in K},
        "knots",
    )
    result = reverse(a, q, h)
    if not result:
        require(not example and q > 2 * h, "uncovered")
        return
    kind, signed, T = result
    stats[kind] += 1
    weights = Counter({s: 4 for s in range(1, h)})
    weights[1] = 8 * L * h
    weights[h] = 1
    W = combine(a, weights)
    weights.update(signed)
    Z = combine(a, weights)
    require(
        sum(Z) == 0
        and all(
            x + y == z and z * (1 - 2 * u) >= 0
            for x, y, z, u in zip(W, T, Z, a, strict=True)
        ),
        "feasible",
    )
    isolated = not any(k > 0 and k + 1 in K for k in K)
    for k in K2:
        if k > 0:
            poly = polynomial(a, {1: Z}, k)
            if not poly or poly[min(poly)] >= 0:
                require(not isolated and not example, "positive test")
                return
    stats["passed"] += 1
    stats["isolated"] += int(isolated)
    stats["endpoints"] += int(endpoints(a, K2))
    stats["positive D"] += int(c[(e - q - h - 1) // 2] > 0)
    stats["ratio"] += int(q > 2 * h)
    stats["multiple passed"] += int(kind == "multiple")
    N = 1 + max(radius(k, K2) for k in K2 if k < 0)
    steps = {3 * (s - h) + 2: s for s in range(h + 1, N + 1)}
    path = {1: Z, **{i: exchange(a, s) for i, s in steps.items()}}
    leading = {}
    for k in K2:
        poly = polynomial(a, path, k)
        require(poly and poly[min(poly)] < 0, ("leading", word, k, poly))
        leading[k] = min(poly), poly[min(poly)]
        stats["contacts"] += 1
        stats["late"] += int(min(poly) > 2)
    if not example:
        return
    return a, K2, leading, weights, steps, path, kind


DEEP = "101000100000011111111001011010"
TIES = "11010100000011000011111110"
UNEQUAL = "111010000000011001101010111110"
MULTIPLE = "111100100000000101001111011111100100"


def realize(a, lead, w, steps, path, start):
    L = len(a)
    n = L // 2
    top = max(x for x, y in lead.values())
    scale = 2**20
    den = scale**top
    signed = Counter({i: x * (den // scale**start) for i, x in w.items()})
    for degree, i in steps.items():
        if degree <= top:
            signed[i] += den // scale**degree
    weights = {i: den - n * signed[i] for i in range(1, L)}
    require(min(weights.values()) >= 0, "ordinary coefficients")
    moved = combine(a, weights)
    heights = [v * n * den + x for v, x in zip(a, moved, strict=True)]
    for i, value in enumerate(heights):
        change = sum((den // scale**k) * v[i] for k, v in path.items() if k <= top)
        require(value == n * ((1 - a[i]) * den - change), "complement")
    peak, at = moved_peak(heights, n * den)
    require(peak < Fraction(data(a)[1], n), "full peak")

    return at


def pair_check(word, stats, example=False):
    a = orient(word)
    h = a[::-1].index(1)
    q = a.index(0)
    _, m, K = data(a)
    P = [1 - x + y for x, y in zip(a, a[::-1], strict=True)]
    interior = [k for k in K if k > 0 and k - 1 in K and k + 1 in K]
    if any(P[k] >= P[k - 1] for k in interior) or not any(
        k < 0 and radius(k, K) >= 2 * h for k in K
    ):
        require(not example, "pair hypothesis")
        return
    stats["pair test"] += 1
    stats["pair only"] += int(not interior and any(k > 0 and k + 1 in K for k in K))
    stats["interior"] += int(bool(interior))
    a = [x for y in a for x in (y,) * 4]
    L = len(a)
    h, q = 4 * h, 4 * q
    e = L - 1
    _, m4, K4 = data(a)
    require(m4 == 4 * m, "quarter")
    result = reverse(a, q, h)
    if result:
        kind, w, T = result
        stats["ordinary"] += 1
    else:
        T = [0] * L
        T[q - 1] = 2
        T[e - h + 1] = -2
        kind = "profile"
        w = {}
        require(not example, "need ordinary")
    U = Counter({s: 4 for s in range(1, h)})
    U[1] = 8 * L * h
    U[h] = 1
    Z = [x + y for x, y in zip(T, combine(a, U), strict=True)]
    require(
        sum(Z) == 0 and all(z * (1 - 2 * u) >= 0 for z, u in zip(Z, a, strict=True)),
        "box",
    )
    N = 1 + max(radius(k, K4) for k in K4 if k < 0)
    steps = {1: 2, 3: 3, **{15 * (s - h) + 8: s for s in range(h + 1, N + 1)}}
    path = {7: Z, **{i: exchange(a, s) for i, s in steps.items()}}
    lead = {}
    for k in K4:
        poly = polynomial(a, path, k)
        require(poly and poly[min(poly)] < 0, ("pair leading", word, k, poly))
        d = min(poly)
        require(k < 0 or d <= 3, "positive degrees")
        stats["pair contacts"] += 1
        stats["midpoint"] += int(k > 0 and d == 3)
        stats["late"] += int(d > 14)
        lead[k] = d, poly[d]
    if not example:
        return

    U.update(w)
    require(endpoints(a, K4), "quarter coverage")
    at = realize(a, lead, U, steps, path, 7)
    require(lead[22] == (3, -2) and not polynomial(a, {1: path[1]}, 22), "midpoint")
    if L == 128:
        require(lead[-24] == (30, -3) and at == [24], "late product")
    print(
        "quarter",
        kind,
        "".join(map(str, word)),
        L,
        K,
        at,
        max(x for x, y in lead.values()),
        {k: v for k, v in lead.items() if (k > 0 and v[0] == 3) or v[0] > 14},
    )


def check_example(word):
    original = list(map(int, word))
    a, K, lead, w, steps, path, kind = inspect(original, Counter(), True)
    L = len(a)
    e = L - 1
    require(endpoints(a, K) and endpoints(original, data(original)[2]), "endpoint test")
    cols = [exchange(a, i) for i in range(1, L)]
    single = [i for i, v in enumerate(cols, 1) if all(slope(a, k, v) < 0 for k in K)]
    require(bool(single) == (word == MULTIPLE), "single")
    T = [0] * L
    T[a.index(0)] = 1
    T[e - a[::-1].index(1)] = -1
    _, p = solve(cols, [0] * L)
    _, r = solve(cols + [T], [0] * L)
    _, s = solve(cols + [directions(a)[0]], [0] * L)
    require(len(r) == len(s) == len(p) + 1, "rank")
    at = realize(a, lead, w, steps, path, 1)
    if word == DEEP:
        require(len(p) == 54 and lead[-21] == (9, -2) and at == [21], "deep example")
    if word == TIES:
        require(len(p) == 48 and lead[-12] == (6, -1) and lead[-11] == (6, -2), "ties")
    if word == UNEQUAL:
        require(len(p) == 56 and a.index(0) == 3 * a[::-1].index(1), "unequal")
    if word == MULTIPLE:
        require(len(p) == 68 and kind == "multiple", "several pairs")
    print(
        word,
        kind,
        L,
        len(p),
        len(r),
        len(s),
        data(original)[2],
        at,
        {k: x for k, x in lead.items() if x[0] > 2},
    )


def main():
    for w in (DEEP, TIES, UNEQUAL, MULTIPLE):
        check_example(w)
    for word in (
        "11001000000101111101001110",
        "1000100111110001001111001010",
        "11001100000000111110000111101110",
    ):
        pair_check(list(map(int, word)), Counter(), True)
    stats = Counter()
    pairs = Counter()
    for n in range(2, 11):
        for xs in combinations(range(1, 2 * n - 1), n - 1):
            a = [0] * (2 * n)
            for i in (0, *xs):
                a[i] = 1
            stats["words"] += 1
            before = stats["long"]
            inspect(a, stats)
            if stats["long"] > before:
                pair_check(a, pairs)
    for key, expected in {
        "words": 66196,
        "long": 150,
        "long isolated": 76,
        "single": 148,
        "passed": 112,
        "isolated": 76,
        "endpoints": 74,
        "ratio": 12,
        "contacts": 1438,
        "late": 10,
    }.items():
        require(stats[key] == expected, (key, stats))
    print(dict(stats))
    for key, expected in {
        "pair test": 130,
        "ordinary": 130,
        "pair only": 48,
        "interior": 6,
        "pair contacts": 3130,
        "late": 14,
    }.items():
        require(pairs[key] == expected, (key, pairs))
    print(dict(pairs))


if __name__ == "__main__":
    main()
