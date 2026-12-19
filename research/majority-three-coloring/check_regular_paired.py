"""Exact dual for the arbitrary-intersection paired threshold estimate.

No optimizer is needed for this replay.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path

m, s = 76, 38
N = 3**m
Q = comb(m, s) * 2 ** (m - s)
scale = 10**12
unit = 10**6
Lnum = 50000
Rnum = 26800
L = F(unit + Lnum, unit)
R = F(unit + Rnum, unit)


def key(i, j, k):
    return (i, j, k) if i <= j else (j, i, k)


def layers(n):
    for i in range(n + 1):
        for j in range(i, n - i + 1):
            yield i, j, n - i - j


def weight(C, mode, d, factor):
    """Add factor times 3^m times the mean profile after d marks."""
    if mode == "both0":
        # Keep only colour zero on marked vertices.
        for r in range(d + 1):
            f = factor * comb(d, r) * 2**r
            for j in range(m - d + 1):
                g = f * comb(m - d, j)
                for k in range(m - d - j + 1):
                    C[key(m - r - j - k, j, k)] += g * comb(m - d - j, k)
    else:
        assert mode in ("one0", "one2")
        for r in range(d + 1):
            f = factor * comb(d, r)
            for h in range(m - d + 1):
                # r occurrences of the suppressed colour become wildcards,
                # and h remain outside the marked positions.
                g = f * comb(m - d, h)
                n = m - r - h
                for i in range(n + 1):
                    p = key(h, i, n - i) if mode == "one0" else key(i, n - i, h)
                    C[p] += g * comb(n, i)


def child(p, positions):
    return key(*(v + int(a in positions) for a, v in enumerate(p)))


def verify(actual_R=R, actual_L=L):
    assert 1 <= actual_R <= R and 1 <= actual_L <= L
    C = defaultdict(int)
    base = 0
    saving = F(0)
    file = Path(__file__).with_name("regular-paired.txt")
    for line in file.read_text().splitlines():
        kind, *name, v = line.split()
        v = int(v)
        assert v >= 0
        if kind == "base":
            assert not name
            base += v * unit
        elif kind in ("first", "second"):
            i, j, k, *axes = map(int, name)
            order = 1 if kind == "first" else 2
            assert i >= 0 and j >= i and k >= 0 and i + j + k == m - order
            assert len(axes) == len(set(axes)) == order and all(
                0 <= a <= 2 for a in axes
            )
            for mask in product(range(2), repeat=order):
                chosen = [a for a, b in zip(axes, mask) if b]
                C[child((i, j, k), chosen)] -= (-1) ** len(chosen) * v * unit * N
        else:
            assert kind == "mark"
            mode, d = name
            d = int(d)
            assert mode in ("both0", "one0", "one2") and 0 <= d < m
            e = Lnum if mode == "both0" else Rnum
            saving += F(v, scale) * (
                (L - actual_L) if mode == "both0" else (R - actual_R)
            )
            base += v * e
            weight(C, mode, d + 1, v * unit)
            weight(C, mode, d, -v * (unit + e))
    weight(C, "both0", 0, base)
    # Eliminate every interior profile by its nonnegative mixed third difference.
    deficit = 0
    for size in range(m - 2):
        for p in layers(size):
            t = C.pop(p, 0)
            if not t:
                continue
            deficit += max(0, -t)
            i, j, k = p
            for a, b, c in product(range(2), repeat=3):
                if a + b + c:
                    C[key(i + a, j + b, k + c)] += t * (-1) ** (1 + a + b + c)
    den = N * unit * scale
    loss = F(deficit, den)
    # Subtract the conditional exact-count objective using a common denominator.
    for p in list(C):
        C[p] *= Q
    for j in range(m - s + 1):
        C[key(s, j, m - s - j)] -= den * comb(m, s) * comb(m - s, j)
    deficit = sum(max(0, -z) for z in C.values())
    loss += F(deficit, den * Q)
    alpha = F(base, unit * scale)
    final = alpha + loss * (L * R) ** m - saving
    print(
        "normalized score",
        float(alpha),
        "coefficient deficit",
        float(loss),
        "saving",
        float(saving),
        "final",
        float(final),
    )
    assert final < F(2304, 1000)
    return final


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
    assert verify(F(10263, 10000)) < F(2295, 1000)
