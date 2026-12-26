"""Exact support thresholds in jump-support.md. Python 3.12, standard library."""

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_displaced_jumps import (
    contact_data,
    corr,
    dot,
    exchange,
    pairs,
    require,
    solve,
)
from check_fractional_cuts import nullspace
from check_run_propagation import slopes


def space(a, sites):
    n = len(a)
    even = [exchange(a, k) for k in range(1, n)]
    odd = [
        [
            (a[i + k] - b if i + k < n else 0) - (a[i - k] - b if i >= k else 0)
            for i, b in enumerate(a)
        ]
        for k in range(1, n)
    ]
    ep = nullspace(even, range(n), n)
    op = nullspace(odd, range(n), n)
    constraints = [x + x for x in ep] + [[-t for t in x] + x for x in op]
    space_basis = nullspace(constraints, sites, 2 * n)
    return even, odd, space_basis


def expand(x, width, den):
    n = len(x) // 2
    return [
        v
        for l, r in zip(x[:n], x[n:], strict=True)
        for v in [l] * width + [0] * (den - 2 * width) + [r] * width
    ]


def repeat(a, den):
    return [x for x in a for _ in range(den)]


def obstruction(a, basis, selected, coeffs, rank):
    # On thirds a strip has unit fine length. The linear rows at
    # 3k, 3k+1, 3k+2 are I_k, E_k, E_k.
    f = repeat(a, 3)
    columns = [[slopes(f, expand(x, 1, 3), k) for k in selected] for x in basis]
    require(
        all(c > 0 for c in coeffs) and all(dot(w, coeffs) == 0 for w in columns),
        "separation",
    )
    require(solve(columns, [0] * len(selected))[1] == rank, "rank of selected rows")
    v = exchange(f, 1)
    if len(a) == 22:
        require(rank + 1 == len(basis) and any(v), "one-dimensional kernel")
        for k in selected:
            require(slopes(f, v, k) == corr(v, k) == 0, ("kernel", k))


def check_path(a, K, v, y, width, den):
    f = repeat(a, den)
    x = expand(v, width, den)
    z = expand(y, width, den)
    require(x == exchange(f, width), "principal exchange")
    require(all(u or not w for u, w in zip(x, z, strict=True)), "box support")
    for k in K:
        for j in range(den if k + 1 in K else 1):
            q = den * k + j
            cross = sum(x[i] * z[i + q] + z[i] * x[i + q] for i in pairs(len(x), q))
            row = (slopes(f, x, q), -corr(x, q), slopes(f, z, q), -cross, -corr(z, q))
            require(row < (0,) * 5, ("path", k, j, den, row))


def replay(a, even, odd, y, width, den):
    # Synthesize the signed correction using the even and odd masks.
    n = len(a)
    r = den * n
    e, _ = solve(even, [x + w for x, w in zip(y[:n], y[n:], strict=True)])
    o, _ = solve(odd, [w - x for x, w in zip(y[:n], y[n:], strict=True)])
    coeff = [Fraction(0)] * (r + 1)
    for j in range(n - 1):
        p = sum(e[j:]) / 2
        q = sum(o[j:]) / 2
        coeff[den * j + width] += p + q
        coeff[den * (j + 1) - width] += -p + q
        coeff[den * j] += -p - q
        coeff[den * (j + 1)] += p - q
    base = repeat(a, den)
    t = Fraction(1, 2**30)
    reserve = Fraction(2, r)
    result = list(base)
    for j in range(1, r):
        c = reserve - t * (j == width) - t**3 * coeff[j]
        require(c >= 0, ("ordinary weight", j))
        if c:
            result = [b + c * v for b, v in zip(result, exchange(base, j), strict=True)]
    expected = [
        1 - b - t * v - t**3 * w
        for b, v, w in zip(
            base, exchange(base, width), expand(y, width, den), strict=True
        )
    ]
    require(
        result == expected
        and min(result) >= 0
        and max(result) <= 1
        and 2 * sum(result) == r,
        "profile",
    )
    scale = 2**90
    scaled = [int(x * scale) for x in result]
    require(all(x * scale == u for x, u in zip(result, scaled, strict=True)), "dyadic")
    new = max(
        sum(scaled[i] * (scale - scaled[i + k]) for i in pairs(r, k))
        for k in range(1 - r, r)
    )
    require(new < den * contact_data(a)[1] * scale**2, "real peak")


def example(word, values, contacts, ts, dim):
    a = list(map(int, word))
    n = len(a)
    c, m, K, J, T = contact_data(a)
    require(
        sum(a) * 2 == n and m == n // 4 and K == contacts and list(T.values()) == ts,
        "contact data",
    )
    covered = {
        p for k in K for i in pairs(n, k) if a[i] and not a[i + k] for p in (i, i + k)
    }
    require(len(covered) == n, "coverage")
    cuts = [i for i, t in enumerate(J) if t]
    sites = cuts + [i + n - 1 for i in cuts]
    even, odd, basis = space(a, sites)
    require(len(basis) == dim, "support dimension")
    v = [-x for x in J[:-1]] + J[1:]
    y = [0] * (2 * n)
    for i, b in zip(sites, values, strict=True):
        y[i] = b
    solve(basis, y)
    solve(basis, v)
    native = 24 if n == 26 else 18
    require(solve(even, [0] * n)[1] == solve(odd, [0] * n)[1] == native, "native ranks")
    if n == 26:
        obstruction(a, basis, [3 * k + 1 for k in (-9, -8, -4, 8)], [1, 1, 3, 5], 3)
        f = repeat(a, 3)
        x = expand(v, 1, 3)
        z = expand(y, 1, 3)
        interior = [3 * k for k in K if k - 1 in K and k + 1 in K and not T[k]]
        require(
            [slopes(f, z, k) for k in interior] == [-10, -2, -42, -79, -57], "aligned"
        )
        table = []
        for k in K:
            if k + 1 not in K or (T[k] and T[k + 1]):
                continue
            entry = [k, slopes(f, z, 3 * k + 1)]
            for d in (0, 1):
                q = 3 * k + 1 + d
                mixed = sum(x[i] * z[i + q] + z[i] * x[i + q] for i in pairs(3 * n, q))
                require(corr(x, q) == -T[k + d], ("orientation", k, d))
                entry.append(None if T[k + d] else mixed)
            table.append(entry)
        require(
            table
            == [
                [-9, 0, None, 10],
                [-8, 0, 10, 2],
                [-7, 0, 2, 42],
                [-6, -79, -37, 0],
                [-5, -79, 0, -22],
                [-4, 0, 57, None],
                [8, 0, 10, None],
            ],
            ("mixed", table),
        )
        check_path(a, K, v, y, 1, 3)
        check_path(a, K, v, y, 3, 11)
        replay(a, even, odd, y, 3, 11)
    else:
        obstruction(a, basis, [9, 12, 13, 29], [153, 23, 454, 454], 3)
        f = repeat(a, 3)
        z = expand(y, 1, 3)
        require(
            [slopes(f, z, k) for k in (9, 12, 7, 10, 13, 28)]
            == [-3, -59, -3, -3, -35, 39],
            "exceptional rows",
        )
        require(2 * m - c[9] - c[11] > 0, "end deficit")
        check_path(a, K, v, y, 2, 5)
        replay(a, even, odd, y, 2, 5)
    print(n, "cells, dimension", dim, "verified obstruction and ordinary descent")


if __name__ == "__main__":
    example(
        "10000001111111011100001100",
        [-11, -17, 1, 5, 17, -16, -21, 16, 12, -1, -5, 20, 21, -21],
        [-9, -8, -7, -6, -5, -4, -3, 2, 3, 8, 9],
        [-1, 0, 0, 0, 0, 0, -1, -1, -1, 0, -1],
        10,
    )
    example(
        "1111100001000001100111",
        [22, -3, -12, 15, -22, 12, -4, 0, -5, -5, 21, -19],
        [-9, -8, -3, -2, 2, 3, 4, 5, 8, 9, 10],
        [-1, -1, 0, -2, -2, 0, 0, 0, -1, -1, 0],
        4,
    )
