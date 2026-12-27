"""Two-moment checks for prime-field quadratic columns, Python 3.10+.

Keep odd_check.py in the same directory. The finite tests are supplemental.
"""

from itertools import product
from math import comb
from random import Random

from odd_check import Field


def point_paths(f):
    """Return (first direction, second direction, first fraction) triples."""
    nz = list(f.F)[1:]
    squares = {f.mul[x][x] for x in nz}
    for c in nz:
        if c in squares:
            continue
        paths = []
        for s in nz:
            t = f.mul[c][f.inv[s]]
            tau = f.mul[f.neg[t]][f.inv[f.sub[s][t]]]
            paths.append((s, t, tau))
        yield c, paths


def momentum(f, values):
    total = squares = 0
    for x in values:
        total = f.add[total][x]
        squares = f.add[squares][f.mul[x][x]]
    return f.add[squares][f.mul[total][total]]


def fails(f, paths, a):
    """Return True on a direct violation of a moment, without derivatives."""
    add, sub, mul = f.add, f.sub, f.mul
    for m in f.F:
        if momentum(f, (mul[sub[a[add[m][d]]][a[sub[m][d]]]][f.inv[mul[2][d]]]
                        for d in range(1, f.q))):
            return True
        for _, p in paths:
            entries = (sub[add[mul[tau][a[add[m][s]]]]
                              [mul[sub[1][tau]][a[add[m][t]]]]][a[m]]
                       for s, t, tau in p)
            if momentum(f, entries):
                return True
    return False


def values(f, coefficients):
    table = [0] * f.q
    for c in reversed(coefficients):
        for x in f.F:
            table[x] = f.add[c][f.mul[x][table[x]]]
    return table


def direct(f, rng):
    paths = list(point_paths(f))
    # Constants, linear and quadratic terms translate the lists by constants.
    # Scaling all coefficients preserves vanishing. Test one monic representative.
    count = 0
    for n in range(3, f.q - 1):
        if f.q <= 9:
            tails = product(f.F, repeat=n - 3)
        else:
            tails = [[0] * (n - 3)] + [[rng.randrange(f.q) for _ in range(n - 3)]
                                       for _ in range(3)]
        for tail in tails:
            a = values(f, [0, 0, 0, *tail, 1])
            assert fails(f, paths, a), (f.q, n, tail)
            count += 1
    for n in range(3):
        assert not fails(f, paths, values(f, [0] * n + [1]))
    mode = "exhaustive normalized" if f.q <= 9 else "sampled"
    print(f"q={f.q} rejected {count} {mode} candidates of degree above two")


def leading(p, q):
    """Check all raw convolutions against the closed expression in (3)."""
    L = (q - 1) // 2
    surviving = []
    for n in range(L + 1, q - 1):
        row = [comb(n, r) % p for r in range(n + 1)]
        vanishes = True
        for k in range(n - L, L + 1):
            raw = sum((1 + (r % 2 == 0) - min(r, 2*k - r))
                      * row[r] * row[2*k - r]
                      for r in range(max(1, 2*k - n), min(2*k, n + 1)))
            twice = ((-1)**k * row[k] + 2*(n - k)*comb(n - 1, k - 1)*row[k]
                     - 8*comb(n, 2*k))
            assert (twice - 2*raw) % p == 0, (q, n, k)
            vanishes &= raw % p == 0
        if vanishes:
            j = sum(row[r] * row[q + 1 - r] for r in range(3, q, 2)
                    if max(r, q + 1 - r) <= n)
            if j % p == 0:
                surviving.append(n)
    expected = []
    if p == 7:
        P = 7
        while P < q:
            expected.append(q - P)
            P *= 7
    assert surviving == sorted(expected), (q, surviving, expected)
    print(f"q={q} leading sums checked, exceptional degrees {surviving}")


def seven(q, P):
    """Use the raw unequal-degree convolution for each separable degree."""
    n = q - P
    low = [comb(n, r) % 7 for r in range(n + 1)]
    for R in range(3, n):
        if R % 7 == 0:
            continue
        upper = [comb(R, r) % 7 for r in range(R + 1)]
        j = sum(low[r] * upper[q + 1 - r] for r in range(3, n + 1, 2)
                if q + 1 - r <= R)
        if j % 7:
            continue
        for total in range(R + 1, min(n + R, q - 1) + 1):
            if total % 2 or total % 7 == 0:
                continue
            term = sum((1 + (r % 2 == 0) - min(r, total - r))
                       * low[r] * upper[total - r]
                       for r in range(P, min(n + 1, total), P)
                       if total - r <= R)
            if term % 7:
                break
        else:
            raise AssertionError((q, n, R))
    print(f"q={q} degree {n} all mixed leading terms checked")


if __name__ == "__main__":
    rng = Random(572)
    for p, poly in ((5, [0, 1]), (7, [0, 1]), (3, [1, 0, 1]),
                    (5, [2, 0, 1]), (3, [1, -1, 0, 1]), (7, [1, 0, 1])):
        direct(Field(p, poly), rng)
    for p, m in ((3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (5, 3),
                 (7, 1), (7, 2), (7, 3), (11, 2), (13, 2), (17, 2)):
        leading(p, p**m)
    for q, P in ((49, 7), (343, 7), (343, 49)):
        seven(q, P)
