"""Exact checks of the tilted edge direction and its balanced translates."""

import sys
from collections import Counter
from fractions import Fraction as F
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_cell_transfers import eliminate
from check_inner_contacts import new_peak, reconstruct
from check_run_propagation import counts, exchange, pairs, require, slopes


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def odd(a, s):
    size = len(a)
    return [
        (a[i + s] - x if i + s < size else 0) - (a[i - s] - x if i >= s else 0)
        for i, x in enumerate(a)
    ]


def cyclic(a, s):
    return [x + y for x, y in zip(exchange(a, s), exchange(a, len(a) - s), strict=True)]


def directions(a):
    L = len(a)
    e = L - 1
    sigma = [1 - 2 * x for x in a]
    counts_by_lag = counts(a)
    m = max(counts_by_lag.values())
    K = {k for k in counts_by_lag if counts_by_lag[k] == m}
    g = [1 + x - y for x, y in zip(a, reversed(a), strict=True)]
    require(L >= 8 and a[0] == 1 and a[e] == 0 and sum(a) * 2 == L, "input")
    U = cyclic(a, 1)
    Z = {k for k in K if not slopes(a, U, k)}
    require(all(slopes(a, U, k) <= 0 for k in K), "unit weakness")
    unmarked = {k for k in Z if g[abs(k)] == (2 if k > 0 else 0)}
    marked = Z - unmarked
    scale = dot(sigma, U)
    v = exchange(a, 1)
    y0 = [
        (4 * i - 2 * e) * v[i] + (2 * e + 1) * x - 4 * e * z
        for i, (x, z) in enumerate(zip(odd(a, e), odd(a, 1), strict=True))
    ]
    y = [scale * x - dot(sigma, y0) * q for x, q in zip(y0, U, strict=True)]
    require(
        dot(sigma, y) == 0 and all(not h or u for h, u in zip(y, U, strict=True)),
        "odd support",
    )

    def P(k):
        return sum(y[i] * (1 - a[i + k]) + a[i] * y[i + k] for i in pairs(L, k))

    for k in K:
        if k + 1 not in K:
            continue
        h = P(k + 1) - P(k)
        if k in Z and k + 1 in Z:
            j = min(abs(k), abs(k + 1))
            expected = (
                -(2 - g[j + 1])
                if k > 0
                else (2 * j - 2 * e + 1) * g[j + 1]
                + (2 * e - 1 - 2 * (j + 1) - 8 * e) * g[j]
            )
            require(h == scale * expected <= 0, "edge formula")
            require((h == 0) == ({k, k + 1} <= unmarked), "marks")
        require(((slopes(a, U, k) + slopes(a, U, k + 1)) << 24) + h <= 0, "edge sign")
    radii = {}
    for k in unmarked:
        r = 0
        while (
            k - 1 - r in K
            and k + 1 + r in K
            and (k < 0 or g[k - 1 - r] == g[k + r] == 2)
        ):
            r += 1
        require(r > 0, "unmarked radius")
        radii[k] = r
    d = [0] * L
    exits = []
    for r in range(1, max(radii.values(), default=0) + 1):
        W = [
            (y[i - r] if i >= r else 0) - (y[i + r] if i + r < L else 0)
            for i in range(L)
        ]
        W[0] -= sum(W)
        X = cyclic(a, r + 1)
        for k, R in radii.items():
            if R < r:
                continue
            b = slopes(a, X, k)
            require(b <= 0 and (R == r or b == 0), "cyclic exit")
            if b:
                continue
            z = slopes(a, W, k)
            require(z == P(k + r) - P(k - r), "truncation")
            require(z < 0 if R == r else z == 0, "translation sign")
            if R == r:
                exits.append((k, r))
        d = [(h << 40) + (x << 24) + q for h, x, q in zip(d, X, W, strict=True)]
    require(all(slopes(a, d, k) < 0 for k in unmarked), "native gain")
    require(
        sum(d) == 0 and all(U[i] or sigma[i] * d[i] >= 0 for i in range(L)),
        "native feasibility",
    )
    return m, sorted(marked), sorted(exits), U, y, d


def solve(cols, target):
    table, pivots = eliminate(zip(*cols, target), len(cols))
    rank = len(pivots)
    if any(row[-1] for row in table[rank:]):
        return rank, None
    solution = [F(0)] * len(cols)
    for row, p in zip(table, pivots):
        solution[p] = row[-1]
    require([dot(row, solution) for row in zip(*cols)] == target, "span")
    return rank, solution


def inside(a, kind, U, target):
    L = len(a)
    operation = odd if kind == "odd" else exchange
    cols = [operation(a, s) for s in range(1, L)]
    rank, original = solve(cols, target)
    if original is not None:
        return rank, "direct", target, original
    c = counts(a)
    m = max(c.values())
    Z = {k for k in c if c[k] == m and slopes(a, U, k) == 0}
    E = sorted(k for k in Z if k + 1 in Z)
    unmarked = sorted(k for k in Z if not slopes(a, exchange(a, L - 1), k))

    def match(x):
        out = [h for h, u in zip(x, U, strict=True) if not u]
        if kind == "even":
            return out + [slopes(a, x, k) for k in unmarked]

        def p(j):
            return sum(x[i] * (1 - a[i + j]) + a[i] * x[i + j] for i in pairs(L, j))

        return out + [p(k + 1) - p(k) for k in E]

    _, co = solve([match(x) for x in cols], match(target))
    if co is None:
        return rank, "profile", target, None
    fitted = [dot(row, co) for row in zip(*cols)]
    require(match(target) == match(fitted), "linear observations")
    return rank, "fitted", fitted, co


def check(word):
    a = list(map(int, word))
    L = len(a)
    m, marks, exits, U, y, d = directions(a)
    re, me, d, even = inside(a, "even", U, d)
    ro, mo, y, os = inside(a, "odd", U, y)
    require(even is not None and os is not None, "implementation")
    A = 128 * L
    # Powers of two keep the new height and position denominators separate.
    height = 1 + int(max(map(abs, d)))
    tau = 1 << (8 * L * A * height).bit_length()
    eps = F(1, 1 << (16 * L * (1 + int(max(map(abs, y))))).bit_length())
    B = 1 << (40 + eps.denominator.bit_length())
    H = 4 * tau * B
    G = B * (8 * H + 1)
    cut = 5 * G // 16
    t = F(1, 1 << (G.bit_length() + H.bit_length() + 100))
    weights = Counter()
    weights[G] += t
    weights[(L - 1) * G] += t - 3 * t * t * tau
    for j, (z, w) in enumerate(zip(even, os, strict=True), 1):
        weights[j * G] += t * t * A * z
        for h in range(j):
            weights[h * G + G // 2] += 2 * t * eps * w
            weights[h * G] -= t * eps * w
            weights[(h + 1) * G] -= t * eps * w
        for lo, hi, value in (
            (cut, cut + 8 * H, F(-1, 8)),
            (cut + 8 * H, cut + 8 * H + 1, H),
        ):
            weights[j * G + lo] += 2 * t * value
            weights[j * G + hi] -= 2 * t * value
    weights.pop(0, None)
    den = lcm(*(x.denominator for x in weights.values()))
    scaled = {k: int(z * den) for k, z in weights.items() if z}
    require(max(scaled.values()) * (L // 2) * G < den, "positive uniform complement")
    red, blue = reconstruct(a, G, den, scaled)
    # Compare with (1) at every breakpoint, including both sides of the pulse.
    support = {0, cut, cut + 8 * H, cut + 8 * H + 1, G // 2}
    phases = sorted(support | {G - i for i in support})
    require(all(i % G in phases for i in red), "unexpected break")
    value = 0
    T = exchange(a, L - 1)
    V = exchange(a, 1)
    D = odd(a, 1)
    for i in range(L):
        for x in phases[:-1]:
            value += red.get(i * G + x, 0)
            sign = -1 if 2 * x < G else 1
            r = min(x, G - 1 - x)
            f = F(-1, 8) if cut <= r < cut + 8 * H else H if r == cut + 8 * H else 0
            expected = (
                a[i]
                + t * (U[i] + eps * sign * y[i] + f * (V[i] + sign * D[i]))
                + t * t * (A * d[i] - 3 * tau * T[i])
            )
            require(expected * den == value, "pointwise change")
    peak = new_peak(red, blue, L * G)
    unit = G * den**2
    gap = m * unit - peak
    require(gap > 0, "peak gain")
    exponent = unit.bit_length() - gap.bit_length()
    if gap << exponent < unit:
        exponent += 1
    require(unit <= gap << exponent < 2 * unit, "gap bracket")
    print(word, m, marks, exits, re, ro, me, mo, exponent)
    return m, re, ro, me, mo, exponent


if __name__ == "__main__":
    expected = [
        (6, 12, 12, "direct", "direct", 732),
        (6, 25, 25, "direct", "direct", 748),
        (7, 24, 24, "fitted", "fitted", 886),
        (7, 28, 28, "fitted", "fitted", 741),
        (7, 28, 28, "fitted", "fitted", 748),
        (7, 28, 28, "fitted", "fitted", 733),
        (7, 25, 26, "fitted", "fitted", 754),
    ]
    samples = [
        "110100001000111011110100",
        "10100001001111101111001000",
        "1110000000011011011110111000",
        "101000000110111101100111100010",
        "100001111111011100000110010100",
        "100000101111011111100010000110",
        "1001111000111111010000000110",
    ]
    for word, result in zip(samples, expected, strict=True):
        require(check(word) == result, "example regression")
