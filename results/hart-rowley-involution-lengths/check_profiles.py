"""Exact recurrence, statistic, moments and unimodality checks for type B."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import factorial

import sympy as sp
from flint import fmpz_poly as Z

one = Z([1])


@cache
def P(m, a, b):
    if min(m, a, b) < 0:
        return Z()
    n = 2 * m + a + b
    if n == 0:
        return one
    p = P(m, a - 1, b) + P(m, a, b - 1).left_shift(2 * m + a)
    if m:
        p += P(m - 1, a, b) * Z([1] * (2 * n - 2))
    return p


def invs(n):
    if n == 0:
        yield (), 0, 0
        return
    for s in [1, -1]:
        for E, m, b in invs(n - 1):
            yield E + (s * n,), m, b + (s == -1)
    for k in range(1, n):
        for E, m, b in invs(n - 2):
            L = [v if abs(v) < k else v + (1 if v > 0 else -1) for v in E]
            for s in [1, -1]:
                yield tuple(L[: k - 1] + [s * n] + L[k - 1 :] + [s * k]), m + 1, b


def length(E):
    return sum(v < 0 for v in E) + sum(
        (x > y) + (-x > y) for x, y in combinations(E, 2)
    )


def enum(n):
    D = Counter((m, b, length(E)) for E, m, b in invs(n))
    z = 0
    for m in range(n // 2 + 1):
        for b in range(n - 2 * m + 1):
            a = n - 2 * m - b
            poly = P(m, a, b)
            assert len(poly) == 1 + 2 * m * (m + a + b) - m + a * b
            assert poly(1) * factorial(m) * factorial(a) * factorial(b) == factorial(n)
            assert Z(poly.coeffs()[::-1]) == P(m, b, a)
            for i, v in enumerate(poly.coeffs()):
                assert D[m, b, m + b * b + 2 * i] == v, (n, m, b, i)
                z += int(v)
    assert z == sum(D.values())
    return z


def values(m, a, b):
    n = 2 * m + a + b
    mean = (3 * m * (2 * m - 1) + 2 * m * (2 * a + 4 * b) + 3 * a * b) / 6
    V = (
        m * (40 * n * n - 48 * n * m + 16 * m * m + 8 * (a + b) - 35)
        + a * b * (15 * n - 10 * m + 15)
    ) / 180
    K = (
        m
        * (a - b)
        * (112 * n * n - 112 * n * m + 32 * m * m - 7 * a * b + 168 * n - 96 * m + 8)
        / 11340
    )
    return mean, V, K


def moments():
    m, a, b = sp.symbols("m a b")
    n = 2 * m + a + b
    mu, v, k = values(m, a, b)
    r = [0, 0, 0]
    for w, child, shift, h in [
        (a, (m, a - 1, b), 0, 1),
        (b, (m, a, b - 1), 2 * m + a, 1),
        (2 * m, (m - 1, a, b), 0, 2 * n - 2),
    ]:
        u, V, K = values(*child)
        delta = u + shift + (h - 1) * sp.Rational(1, 2) - mu
        var = V + (h * h - 1) * sp.Rational(1, 12)
        r[0] += w * delta
        r[1] += w * (var + delta**2 - v)
        r[2] += w * (6 * K + 3 * var * delta + delta**3 - 6 * k)
    assert all(sp.expand(x) == 0 for x in r)
    count = 0
    for m, a, b in product(range(6), range(7), range(7)):
        q = [int(t) for t in P(m, a, b).coeffs()]
        mu, V, K = values(F(m), F(a), F(b))
        for j, u in [(1, 0), (2, V), (3, 6 * K)]:
            assert sum(t * (i - mu) ** j for i, t in enumerate(q)) == u * sum(q)
        count += 1
    print(
        "Symbolic moment identities verified, profiles cross-checked", count, flush=True
    )


def profiles(N):
    prev = {(0, 0): one}
    older = {}
    count = 1

    def at(tab, m, b):
        return tab.get((m, b), Z())

    for n in range(1, N + 1):
        row = {}
        V = Z([1] * (2 * n - 2))
        for m in range(n // 2 + 1):
            r = n - 2 * m
            for b in range(r + 1):
                a = r - b
                f = (
                    at(prev, m, b)
                    + at(prev, m, b - 1).left_shift(2 * m + a)
                    + at(older, m - 1, b) * V
                )
                co = f.coeffs()
                assert len(f) == 2 * m * (m + r) - m + a * b + 1
                j = 1
                while j < len(co) and co[j] >= co[j - 1]:
                    j += 1
                while j < len(co) and co[j] <= co[j - 1]:
                    j += 1
                assert j == len(co), (n, m, a, b, j)
                if a <= b:
                    assert co == row.get((m, a), f).coeffs()[::-1]
                row[m, b] = f
                count += 1
        older, prev = prev, row
    print("Unimodal profiles through rank", N, "including rank zero", count)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    t = sum(enum(n) for n in range(10))
    print(t, "signed involutions compared through rank 9", flush=True)
    assert t == 209705
    moments()
    assert profiles(80) == 46781
