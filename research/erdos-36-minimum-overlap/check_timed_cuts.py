"""Exact checks for the additional theorem in fractional-cuts.md. Python 3.12, standard library."""

import sys
from fractions import Fraction
from math import comb, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_displaced_jumps import (
    contact_data,
    conv,
    corr,
    dot,
    exchange,
    heights,
    pairs,
    require,
    solve,
)
from check_fractional_cuts import double, nullspace, row
from check_run_propagation import slopes, words


def layers(jump, R):
    n = len(jump) - 1
    # For each coefficient of (1-z)^(2j-1), add the aggregate translated weight.
    u = [[0] * (2 * n)]
    v = [[0] * (2 * n)]
    for j in range(1, n):
        kernel = [(-1) ** i * comb(2 * j - 1, i) for i in range(2 * j)]
        data = []
        for d in (j, j - 1):
            total = [0] * (n + 1)
            for c in range(1, n):
                if jump[c]:
                    for q in range(max(0, d - (n - 1 - c)), min(c - 1, d) + 1):
                        total[c - q] += (
                            jump[c] * comb(c - 1, q) * comb(n - 1 - c, d - q)
                        )
            data.append(total)
        a = [0] * (2 * n)
        b = [0] * (2 * n)
        wide = conv(kernel, [1, R, 1])
        for c in range(1, n):
            if data[0][c]:
                for i, x in enumerate(kernel):
                    a[2 * c + i] += data[0][c] * x
            if data[1][c]:
                for i, x in enumerate(wide):
                    b[2 * c - 2 + i] += data[1][c] * x
        u.append(a)
        v.append(b)
    return u, v


def depth(a, K, T):
    F = {2 * k for k in K} | {2 * k + 1 for k in K if k + 1 in K}
    marks = {2 * k for k in K if k - 1 not in K or k + 1 not in K or T[k]}
    r = {k: min(abs(k - w) for w in marks) for k in F}
    d = {k: r[k] // 2 for k in F}
    p = {}
    order = {}
    unit = exchange(a, 1)
    residual = {q for q in K if slopes(a, unit, q) == corr(unit, q) == 0}

    def distance(q):
        return min(abs(q - i) for i in K if i not in residual)

    for k in F:
        paired = any(T[w // 2] for w in marks if abs(k - w) == r[k])
        order[k] = 1 if d[k] == 0 else 3 * d[k] + 1 - 2 * int(paired)
        p[k] = order[k] // 3
        require(
            p[k] == min(distance(k // 2), distance((k + 1) // 2)), ("residual", a, k)
        )
    return F, d, p, order


def small():
    total = 0
    count = 0
    for n in range(2, 13, 2):
        for rest in words(n - 1, n // 2 - 1):
            a = [1] + rest
            _, _, K, J, T = contact_data(a)
            if max(T.values()) > 0:
                continue
            total += 1
            aa = double(a)
            _, _, _, order = depth(a, K, T)
            u, v = layers(J, 4 * n)
            x = {3 * i: u[i] for i in range(1, n)}
            x.update({3 * i - 2: v[i] for i in range(1, n)})
            zero = [0] * (2 * n)
            require(all(sum(f) == 0 for f in x.values()), "mass")
            for k, h in order.items():
                for ell in range(1, h + 1):
                    gain = slopes(aa, x.get(ell, zero), k)
                    for j in range(1, ell):
                        if j in x and ell - j in x:
                            gain -= sum(
                                x[j][i] * x[ell - j][i + k] for i in pairs(2 * n, k)
                            )
                    require(
                        gain < 0 if ell == h else gain == 0, ("order", a, k, ell, h)
                    )
                count += 1
    print("small boards and active fine knots", total, count)


def ranks(word, den=2**24):
    a = list(map(int, word))
    n = len(a)
    size = 2 * n
    _, m, K, J, T = contact_data(a)
    require(2 * sum(a) == n and max(T.values()) <= 0, "hypotheses")
    covered = {
        i for k in K for j in pairs(n, k) if a[j] and not a[j + k] for i in (j, j + k)
    }
    require(len(covered) == n, "endpoint test")
    F, d, p, order = depth(a, K, T)
    aa = double(a)
    M = [i for i in range(size) if J[i // 2] or J[i // 2 + 1]]
    E = [exchange(aa, i) for i in range(1, size)]
    u, v = layers(J, 4 * n)
    require(
        v[1] == [(4 * n - 2) * x + y for x, y in zip(E[0], E[1], strict=True)],
        "first layer",
    )
    oldsites = [
        i
        for i in M
        if all(
            abs(2 * c - ((i + s) // 2 * 2 + 1)) > 2 * d[k] - 1
            for k in F
            if d[k]
            for s in (k, -k)
            if 0 <= i + s < size
            for c in range(1, n)
            if J[c]
        )
    ]
    oldrows = [[1] * size] + [row(aa, k, 1) for k in F if d[k]]
    old = nullspace(oldrows, oldsites, size)
    _, previous = solve(E + old, [0] * size)
    sites = []
    forbidden = {abs(k) for k in F if p[k] >= 2}
    for i in M:
        if not any(i - l in forbidden for l in sites):
            sites.append(i)
    rows = [[1] * size]
    for k in sorted(F):
        if p[k] > 0:
            rows.append(row(aa, k, 1))
            for j in range(1, p[k] + 1):
                rows.append(row(v[j], k, 0))
                if j < p[k]:
                    rows.append(row(u[j], k, 0))
    Y = nullspace(rows, sites, size)
    _, rank = solve(E, [0] * size)
    print(
        "ncell",
        n,
        "m",
        m,
        "old sites",
        len(oldsites),
        "new",
        len(sites),
        "dim",
        len(Y),
        "loss",
        size - 1 - rank,
        "left before",
        size - 1 - previous,
        "order",
        max(order.values()),
        flush=True,
    )
    require(previous < size - 1, "earlier screen")
    # Truncate after the last order that matters at any contact.
    h = max(order.values())
    scale = den**h
    target = [
        sum(den ** (h - 3 * j) * u[j][i] for j in range(1, h // 3 + 1))
        + sum(den ** (h + 2 - 3 * j) * v[j][i] for j in range(1, (h + 2) // 3 + 1))
        for i in range(size)
    ]
    co, total = solve(E + Y, target)
    require(total == size - 1, "rank")
    w = [Fraction(1, n) - x / scale for x in co[: size - 1]]
    require(min(w) > Fraction(1, 2 * n), "weights")
    factor = lcm(*(x.denominator for x in w))
    iw = [int(factor * x) for x in w]
    q = [factor * x + dot(iw, r) for x, r in zip(aa, zip(*E, strict=True), strict=True)]
    require(min(q) >= 0 and max(q) <= factor and sum(q) == n * factor, "box")
    heights_by_lag = heights(q, factor)
    gap = 2 * m * factor**2 - max(heights_by_lag)
    require(gap > 0, "peak")
    k = size - 1 - heights_by_lag.index(max(heights_by_lag))
    print(
        "worst",
        k,
        "order",
        order[k],
        "slack bits",
        (2 * factor**2).bit_length() - gap.bit_length(),
        "contacts",
        K,
        flush=True,
    )


def obstruction():
    a = list(map(int, "111110010000"))
    _, peak, K, J, T = contact_data(a)
    _, _, p, _ = depth(a, K, T)
    require(
        K == list(range(4, 9)) and {k for k in p if p[k]} == set(range(10, 15)),
        "test lags",
    )
    aa = double(a)
    w = double([0, 1, 0, 1, 0, 2, -1, 1, 1, 0, 1, 0])
    require(all(dot(w, exchange(aa, i)) == 0 for i in range(1, 24)), "dual")
    M = [i for i in range(24) if J[i // 2] or J[i // 2 + 1]]
    require(M == list(range(8, 18)), "support")
    first = row(aa, 10, 1)
    second = row(aa, 12, 1)
    require(
        all(2 * w[i] == 1 - 4 * first[i] + 3 * second[i] for i in M),
        "slope combination",
    )
    for R in (0, 1, 48):
        _, z = layers(J, R)
        require(dot(w, z[2]) == 7 * (R - 2), "separation")
    other = [2 * x + y for x, y in zip(a, exchange(a, 4), strict=True)]
    require(
        peak == 4
        and min(other) >= 0
        and max(other) <= 2
        and max(heights(other, 2)) == 12,
        "alternative",
    )
    print("coefficient obstruction and separate exchange checked")


if __name__ == "__main__":
    obstruction()
    small()
    ranks("1100001000111110")
    ranks("100011111010010001")
    ranks("110011111100000000111001")
    ranks("1010010111111110000000101001")
    ranks("100001001111101111110000000101")
    ranks("111100100000000101001111011111100100")
    ranks("101000111111101101010100000000000101111110011010")
    ranks("11111000110000010000100010000111111101111111000010")
