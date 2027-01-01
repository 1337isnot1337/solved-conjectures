"""Exact mixed closure moments for the 176 rooted cycle types.

A table entry counts two submatchings, indexed by the two ordinary
support sizes and their intersection. This is a direct bit walk on
each alternating cycle, including a separate diagonal for equal colours.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb as C


def parts(n, low):
    if not n:
        yield ()
    for i in range(low, n + 1):
        for p in parts(n - i, i):
            yield (i,) + p


def types():
    return [(j,) + tail for j in range(2, 18) for tail in parts(17 - j, 2)]


def mon(a, b):
    # A packed monomial in three exponents, all below 64.
    return 4096 * a + 64 * b + a * b


@cache
def block(k, z):
    # One bit per edge. At the vertex between consecutive edges,
    # record the first and second bit in their respective colour order.
    # Omit the last vertex only on the cycle through the root.
    out = defaultdict(int)
    for x in (0, 1):
        dp = {(x, 0): 1}
        for j in range(1, 2 * k):
            nxt = defaultdict(int)
            for (a, r), n in dp.items():
                for b in (0, 1):
                    nxt[b, r + (mon(a, b) if j % 2 else mon(b, a))] += n
            dp = nxt
        for (a, r), n in dp.items():
            out[r + (0 if z else mon(x, a))] += n
    assert sum(out.values()) == 4**k
    return out


@cache
def poly(p, z=False):
    if not p:
        return {0: 1}
    out = defaultdict(int)
    for r, n in block(p[0], z).items():
        for s, m in poly(p[1:]).items():
            out[r + s] += n * m
    return out


def table(p):
    d = poly(p, True)
    assert sum(d.values()) == 2**34
    return {(k >> 12, k >> 6 & 63, k & 63): v for k, v in d.items()}


def inputs(forms):
    # Expand the ordered exterior-index pair by its intersection size.
    fixed = forms.get(("one",), F())
    coeff = defaultdict(F)

    def indices(t, j):
        return range(t + 1) if j == -1 else [j]

    for key, x in forms.items():
        if key[0] == "one":
            continue
        t = (33 - key[1]) // 3
        if key[0] == "mean":
            _, _, a, j = key
            for r in indices(t, j):
                u = a + 3 * r
                fixed += x * 33 * C(t, r) * F(C(16, u // 2), C(33, u))
        else:
            assert key[0] == "raw"
            _, _, a, b, i, j, k = key
            for r in indices(t, j):
                for s in indices(t, k):
                    for w in range(max(0, r + s - t), min(r, s) + 1):
                        u, v, z = a + 3 * r, b + 3 * s, i + 3 * w
                        num = C(t, r) * C(r, w) * C(t - r, s - w)
                        den = C(33, u) * C(u, z) * C(33 - u, v - z)
                        coeff[u, v, z] += x * F(num, den)
    return fixed, coeff


def prices(forms):
    ts = types()
    assert len(ts) == len(set(ts)) == 176
    fixed, coeff = inputs(forms)
    # The 17 doubled edges of one matching are cycles of half-length one.
    same = table((1,) * 17)
    common = fixed + 33 * sum(x * same.get(p, 0) for p, x in coeff.items())
    out = {}
    for t in ts:
        freq = table(t)
        out[t] = common + 33 * 32 * sum(x * freq.get(p, 0) for p, x in coeff.items())
    return out
