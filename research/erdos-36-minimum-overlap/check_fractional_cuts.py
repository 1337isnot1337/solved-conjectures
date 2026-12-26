"""Exact ordinary exchanges for fractional-cuts.md. Python 3.12, standard library."""

import sys
from fractions import Fraction
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_displaced_jumps import (
    contact_data,
    corr,
    dot,
    exchange,
    heights,
    jump_profiles,
    jumps,
    pairs,
    require,
    solve,
)
from check_run_propagation import slopes


def double(x):
    return [z for z in x for _ in range(2)]


def nullspace(rows, sites, size):
    matrix = [[Fraction(row[i]) for i in sites] for row in rows]
    pivots = []
    for i in range(len(sites)):
        r = len(pivots)
        p = next((j for j in range(r, len(matrix)) if matrix[j][i]), None)
        if p is None:
            continue
        matrix[r], matrix[p] = matrix[p], matrix[r]
        matrix[r] = [x / matrix[r][i] for x in matrix[r]]
        for j, row in enumerate(matrix):
            if j != r and row[i]:
                matrix[j] = [
                    x - row[i] * z for x, z in zip(row, matrix[r], strict=True)
                ]
        pivots.append(i)
    out = []
    for i in range(len(sites)):
        if i not in pivots:
            v = [Fraction(0)] * size
            v[sites[i]] = 1
            for j, p in enumerate(pivots):
                v[sites[p]] = -matrix[j][i]
            require(all(dot(row, v) == 0 for row in rows), "nullspace")
            out.append(v)
    return out


def row(x, k, unit):
    n = len(x)
    return [
        (unit - x[i + k] if 0 <= i + k < n else 0) - (x[i - k] if 0 <= i - k < n else 0)
        for i in range(n)
    ]


def data(a, v):
    n = len(a)
    _, m, K, J, T = contact_data(a)
    require(sum(a) * 2 == n and a[0] and sum(v) == 0, "balance")
    require(all(x * (1 - 2 * y) >= 0 for x, y in zip(v, a, strict=True)), "inward")
    ends = {
        i for k in K for j in pairs(n, k) if a[j] and not a[j + k] for i in (j, j + k)
    }
    require(len(ends) == n, "coverage")
    Z = set()
    dv = jumps(v)
    for k in K:
        b = slopes(a, v, k)
        require((b, -corr(v, k)) <= (0, 0), "weak parent")
        if b == corr(v, k) == 0:
            Z.add(k)
            cross = (
                corr([x + y for x, y in zip(J, dv, strict=True)], k)
                - T[k]
                - corr(dv, k)
            )
            require((T[k], cross, corr(dv, k)) <= (0, 0, 0), ("correlation", k))
    require(Z, "nontrivial second step")
    marked = {
        2 * k
        for k in Z
        if k - 1 not in Z
        or k + 1 not in Z
        or T[k]
        or corr(dv, k)
        or corr([x + y for x, y in zip(J, dv, strict=True)], k)
    }
    old = {2 * k for k in K if k - 1 not in K or k + 1 not in K or T[k]}
    F = {2 * k for k in Z} | {2 * k + 1 for k in Z if k + 1 in Z}
    depth = {k: min(abs(k - d) for d in marked) // 2 for k in F}
    protect = sorted(k for k in F if depth[k] or min(abs(k - d) for d in old) > 1)
    support = [c for c in range(1, n) if J[c] or dv[c]]

    def dist(i):
        return (
            min(max(c - i // 2, i // 2 + 1 - c) for c in support)
            if 0 <= i < 2 * n
            else n + 1
        )

    M = {i for i in range(2 * n) if v[i // 2] or J[i // 2] or J[i // 2 + 1]}
    sites = sorted(
        i
        for i in M
        if all(
            i + s not in M and dist(i + s) > d
            for k, d in depth.items()
            if d
            for s in (k, -k)
        )
    )
    equations = [[1] * (2 * n)] + [
        row(double(x), k, u) for k in protect for x, u in ((a, 1), (v, 0))
    ]
    W = nullspace(equations, sites, 2 * n)
    if n == 24:
        require(
            T[8] == 1 and Z == {11, 12, 13} and corr(v, 8) == 4, "one-cell exception"
        )
    print(
        n,
        "m",
        m,
        "unit",
        max(slopes(a, exchange(a, 1), k) for k in K),
        "contacts",
        len(K),
        "parent",
        sorted(Z),
        "protected",
        protect,
        "depth",
        max(depth.values()),
        "sites",
        sites,
        "basis",
        len(W),
    )
    return m, W, depth


def example(word, p=None, r=None, beta=128, bits=100, parent=2**34):
    a = list(map(int, word))
    n = len(a)
    v = [0] * n
    if p == "unit":
        v = exchange(a, 1)
    elif p is not None:
        v[p] = -1
        v[r] = 1
    m, W, depth = data(a, v)
    twice = double(a)
    E = [exchange(twice, s) for s in range(1, 2 * n)]
    _, rank = solve(E, double(v))
    f = [parent * x + y for x, y in zip(a, v, strict=True)]
    require(max(heights(f, parent)) == m * parent**2, "parent peak")
    require(
        {i + 1 - n for i, y in enumerate(heights(f, parent)) if y == m * parent**2}
        == {k // 2 for k in depth if k % 2 == 0},
        "exact survivors",
    )
    z, scale = jump_profiles(f, 2**bits, beta, 0)
    den = scale * parent
    target = [x - den * y for x, y in zip(z, twice, strict=True)]
    print("rank", rank, "max", 2 * n - 2)
    weights, combined = solve(E + W, target)
    require(combined == 2 * n - 1, "sum of spaces")
    w = [Fraction(1, n) - c / den for c in weights[: 2 * n - 1]]
    require(min(w) > Fraction(1, 2 * n), "weight reserve")
    q = [x + dot(w, row0) for x, row0 in zip(twice, zip(*E, strict=True), strict=True)]
    residual = [
        x - sum(t * u[i] for t, u in zip(weights[len(E) :], W, strict=True))
        for i, x in enumerate(z)
    ]
    require(
        all((1 - x) * den == y for x, y in zip(q, residual, strict=True)), "complement"
    )
    require(min(q) >= 0 and max(q) <= 1 and sum(q) == n, "box")
    denominator = lcm(*(x.denominator for x in q))
    scores = heights([int(x * denominator) for x in q], denominator)
    gap = Fraction(2 * m * denominator**2 - max(scores), denominator**2)
    require(gap > 0, "full peak")
    k = 2 * n - 1 - scores.index(max(scores))
    print(
        "worst corrected lag",
        k,
        "order",
        1 + depth[k],
        "gap exponent",
        gap.denominator.bit_length() - gap.numerator.bit_length(),
    )


if __name__ == "__main__":
    example("1011011100000001101101")
    example("111111110101100100000000", "unit")
    example("111010010100000000111110111010")
    example("11001100000000111110000111101110")
    example("10100000101111110110011000", 22, 7)
    example("10100100000111111101001100", 5, 6)
    example("1100010000011111111101100001101000", 5, 8)
    example("1111101000010000001010001111111100", 4, 5)
    example("111110110000011100010000100000001101110111111101011000", 7, 51)
