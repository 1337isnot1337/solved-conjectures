"""Rational replay of the two-sided interpolation test for Erdős #36."""

import sys
from fractions import Fraction as F
from itertools import combinations, pairwise
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_adjacent_contacts import dot, midpoint_row
from check_cell_transfers import columns, expansions, gradients, slopes
from check_end_depths import endpoint_counts
from check_mirror_paths import auto, graph
from check_plateau_exchanges import require

A = [int(c) for c in "11000000110111110110101000"]
D = [
    -1,
    -1,
    10,
    2,
    1,
    1,
    1,
    1,
    -10,
    -2,
    8,
    -1,
    -1,
    -1,
    -12,
    -7,
    1,
    -1,
    -1,
    1,
    -9,
    1,
    -11,
    12,
    12,
    7,
]
RIGHT = [0, 1, -1, 0, -1, -2, -2, -2, 2, -2, 0, -3, -2]
N = 2048
T = 1 << 48


# Coefficients in ascending order. All polynomial operations are exact.
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q, c=1):
    r = p[:] + [0] * max(0, len(q) - len(p))
    for i, t in enumerate(q):
        r[i] += c * t
    return trim(r)


def mul(p, q):
    r = [0] * (len(p) + len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return trim(r)


def variations_at(seq, x):
    values = [sum(t * x**j for j, t in enumerate(p)) for p in seq]
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in pairwise(signs))


def root_count(p):
    # Remove the endpoint factor X-1. Check simplicity on the whole line.
    require(sum(p) == 0, "endpoint root")
    q = [-sum(p[:i]) for i in range(1, len(p))]
    require(
        mul([-1, 1], q) == p and sum(q) and sum(q[::2]) != sum(q[1::2]),
        "endpoint removal",
    )
    seq = [q, [j * t for j, t in enumerate(q) if j]]
    while len(seq[-1]) > 1:
        r, b = seq[-2], seq[-1]
        while len(r) >= len(b):
            r = add(r, [0] * (len(r) - len(b)) + b, -F(r[-1], b[-1]))
        require(r, "squarefree polynomial")
        seq.append([-a for a in r])
    return variations_at(seq, -1) - variations_at(seq, 1)


def inner(p, q):
    # Normalized semicircle moments.
    return sum(
        F(t * comb(2 * i, i), 4**i * (i + 1)) for i, t in enumerate(mul(p, q)[::2])
    )


def basis(n):
    u = [[1], [0, 2]]
    for j in range(2, n):
        u.append(add([0] + [2 * t for t in u[-1]], u[-2], -1))
    c = [add(u[j], u[j - 1] if j else [], -1) for j in range(n)]
    s = [add(u[j], u[j - 1] if j else []) for j in range(n)]
    t = [[1]] + [add(u[j], u[j - 2] if j >= 2 else [], -1) for j in range(1, n)]
    # t[j] represents twice T_j for j>0.
    return c, s, t


def symmetric_part(a, c):
    n = len(a) // 2
    g = []
    for j in range(n):
        g = add(g, c[j], a[n + j] + a[n - 1 - j] - 1)
    return g


def check_rows():
    tested = 0
    for n in range(2, 6):
        c, s, t = basis(2 * n)
        for red in combinations(range(2 * n), n):
            a = [int(i in red) for i in range(2 * n)]
            g = symmetric_part(a, c)
            sig = [1 - 2 * x for x in a]
            for j in range(2 * n):
                plus, minus = (midpoint_row(a, k) for k in (j, -j - 1))
                right, left = gradients(a, [j, -j])
                for l in range(n):
                    i = n + l
                    v = inner(mul(g, s[l]), c[j])
                    require(
                        v == plus[i] - plus[-1 - i] == minus[i] - minus[-1 - i],
                        "two signed interval rows",
                    )
                    if l:
                        # Symmetric balanced basis C_l - C_0.
                        p = add(c[l], [1], -1)
                        y = [-sum(p[:k]) for k in range(1, len(p))]
                        v = inner(mul(g, y), t[j]) / (2 if j else 1)
                        for row in (right, left):
                            require(
                                v == row[i] + row[-1 - i] - row[n] - row[n - 1],
                                "native rows",
                            )
                    tested += 1
                require(
                    dot(plus, sig) == a[j] + a[-1 - j] - 1 == -dot(minus, sig),
                    "projection",
                )
    return tested


def replay(u):
    # Byte slots prevent carries in this integer convolution.
    den = 60 * T
    heights = []
    for a, d, o in zip(A, D, u, strict=True):
        first = [60 * d - o] * (N // 4) + [60 * (d - abs(d)), 60 * (d + abs(d))] * (
            N // 8
        )
        changes = first + [120 * d - y for y in reversed(first)]
        heights.extend(a * den + y for y in changes)
    require(
        min(heights) >= 0 and max(heights) <= den and sum(heights) == 13 * N * den,
        "box and mass",
    )
    count = len(heights)
    size = ((count * den**2).bit_length() + 7) // 8

    def pack(seq):
        return int.from_bytes(
            b"".join(t.to_bytes(size, "little") for t in seq), "little"
        )

    product = pack(reversed(heights)) * pack(den - x for x in heights)
    raw = product.to_bytes((2 * count - 1) * size, "little")
    values = [
        int.from_bytes(raw[j : j + size], "little") for j in range(0, len(raw), size)
    ]
    require(len(values) == 106495 and max(values) < 6 * N * den**2, "full real peak")
    top = max(values)
    peaks = [i + 1 - count for i, t in enumerate(values) if t == top]
    gap = F(6 * N * den**2 - max(values), N * den**2)
    print("Fine peak shifts in grid units", peaks, "gap times T squared", gap * T * T)
    return peaks, gap * T * T


def example():
    sig = [1 - 2 * x for x in A]
    _, k, starts, marked, reachable, _, _, odd, h, m = graph(A)
    require(m == 6 and k == [-10, -8, -7, -6, 1, 2, 3, 4, 5, 6, 7, 10], "active shifts")
    require(
        endpoint_counts(A, k) == (13, 13) and marked == {1, 7} and 18 in reachable,
        "graph",
    )
    v = [x - y for x, y in zip(A, reversed(A), strict=True)]
    for i, l, j in ((7, 10, 3), (10, 18, 7)):
        require(
            (j in starts or -1 - j in starts)
            and l - i in (j, j + 1)
            and v[i] * v[l] * (-1) ** (l - i - j) == 1,
            "path",
        )
    require(
        sum(D) == 0 and min(x * y for x, y in zip(sig, D, strict=True)) > 0,
        "weak mean signs",
    )
    require(
        slopes(gradients(A, k), D) == [-41] + [0] * 10 + [-51] and auto(D, 4) == -155,
        "weak mean",
    )
    c, _, _ = basis(13)
    g = symmetric_part(A, c)
    require(
        g == mul([2, -2], [1, 8, -20, -80, 128, 384, -320, -768, 256, 512]),
        "polynomial",
    )
    r = root_count(g)
    require(r == 5 and max(max(j, -j - 1) for j in starts) + r == 12, "root condition")
    z = [-x for x in reversed(RIGHT)] + RIGHT
    require(
        slopes([midpoint_row(A, j) for j in range(8)], z) == [-1] * 8, "interpolation"
    )
    prim = [2 * sum(D[:i]) + y for i, y in enumerate(D)]
    require(
        dot(sig, z) == 4 and dot(sig, prim) == 36 and not any(slopes(h, prim)),
        "primitive",
    )
    u = [9 * x - y for x, y in zip(z, prim, strict=True)]
    require(starts == [-8, -7, 1, 2, 3, 4, 5, 6], "tied intervals")
    h0 = midpoint_row(A, 0)
    require(dot(h0, prim) == -116 and dot(h0, u) == 107, "outside the tied intervals")
    require(slopes(h, u) == [-9] * 8 and dot(sig, u) == 0, "lift to odd space")
    mag = list(map(abs, D))
    re, (b,) = expansions(columns(A), [D])
    ro, (p, q) = expansions(odd, [u, mag])
    require(re == ro == 25, "distance ranks")

    def cost(y):
        return 8 * sum(j * abs(x) for j, x in enumerate(y, 1))

    total = sum(map(abs, b)) + cost(p) / 60 + 512 * cost(q)
    require(total / T < F(1, 13 * N), "complement reserve")
    require(all(abs(y) <= 60 * x for x, y in zip(mag, u, strict=True)), "inward halves")
    scores = [7200 * auto(D, j) + 3600 * auto(mag, j) + auto(u, j) for j in k[1:-1]]
    require(min(scores) == 32795 and max(map(abs, slopes(h, mag))) == 44, "margins")
    peaks, gap = replay(u)
    require(peaks == [4 * N] and gap == F(min(scores), 7200), "peak and exact gap")
    print("Sign changes", r, "distance ranks", re, ro, "cost bound", int(total) + 1)


if __name__ == "__main__":
    example()
    print("Basis checks", check_rows())
