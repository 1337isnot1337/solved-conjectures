#!/usr/bin/env python3
"""Exact scalar and pulse checks for the harmonic correction in Erdős 36."""

import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_adjacent_contacts import autocorrelation as ac
from check_adjacent_contacts import dot, midpoint_row, odd_column
from check_cell_transfers import columns, expansions, gradients, slopes
from check_end_depths import data, endpoint_counts
from check_plateau_exchanges import require


def constants():
    # The analytical bounds use pi < 22/7.
    beta = F(41, 10)
    require(F(22, 7) ** 2 < 10, "cosine estimate")
    require(1 + 20 * F(1, 6) * F(5, 6) < beta, "small t")
    require(6 * F(3, 4) >= 4, "chord")
    a = F(44, 7)
    b = beta - F(5, 4) * a
    c = a / 4 - 1
    require(b * b < 4 * a * c, "last interval")
    require(1 - 2 * F(379005, 1000000) < F(242, 1000), "White")
    require(1 - beta * F(242, 1000) > 0 and 9 > beta, "uniform margin")


def combine(rows, coeff):
    require(len(rows) == len(coeff), "column count")
    return [dot(coeff, entries) for entries in zip(*rows, strict=True)]


def check():
    a = list(map(int, "001001111101011000"))
    sigma = [1 - 2 * t for t in a]
    _, _, m, plus, minus = data(a)
    K = sorted([-k for k in minus] + plus)
    require(sum(sigma) == 0 and m == 4 and endpoint_counts(a, K) == (9, 9), "word")
    d = [2, 2, -2, 1, 2, -1, -1, -2, -1, -2, 3, -2, 1, -5, -2, 3, 2, 2]
    even = columns(a)
    odd = [odd_column(a, j) for j in range(1, len(a))]
    u = [-v for v in odd[12]]
    require(expansions(even, [d])[0] == expansions(odd, [u])[0] == 15, "spans")
    require(min(i * j for i, j in zip(d, sigma)) >= 1, "strict inwardness")
    B = slopes(gradients(a, K), d)
    require(B == [-1, -3, 0, 0, 0, 0, -6, -5, -8, -12], "weak slopes")
    Z = [k for k, b in zip(K, B) if b == 0]
    require(Z == [-2, -1, 1, 2] and ac(d, 2) == -3, "rising knot")
    H = {k: dot(midpoint_row(a, k), u) for k in K if k + 1 in K}
    require([H[-2], H[1]] == [-2, -1], "zero edges")
    tau = F(1, 16)
    deficits = [
        -(i + j + tau * H[k])
        for k in H
        for i, j in [(B[K.index(k)], B[K.index(k + 1)])]
    ]
    require(min(deficits) > 0, "all open edges")
    require(min(i * j - tau * abs(v) for i, j, v in zip(sigma, d, u)) > 0, "half signs")
    x = combine(even, [9, 8, 5, 2, -2, -5, -8, -9, -10, -9, -8, -5, -2, 2, 5, 8, 9])
    y = combine(odd, [3, 6, 9, 10, 10, 9, 6, 3, 0, -3, -6, -9, -10, -10, -9, -6, -3])
    require(all(abs(i) + abs(j) < 100 for i, j in zip(x, y)), "pulse signs")
    G = dict(zip(K, slopes(gradients(a, K), sigma)))
    require(G[2] == 0, "uniform correction at 2")
    gain = {k: 10000 * ac(sigma, k) + ac(x, k) + ac(y, k) - 15000 * G[k] for k in K}
    require(min(gain.values()) > 0, "all integer certificates")
    print("ten pulse margins", list(gain.values()))

    # One concrete choice in (7). The margin at any active edge in the
    # middle half before inserting the periods is at least min(deficits)/4.
    eta, delta = F(1, 200), F(1, 64)
    periods = 2**14
    base = [[v + t * tau * q for v, q in zip(d, u)] for t in (-1, 1)]
    rest = [[(v - eta * 100 * s) / (1 - delta) for v, s in zip(z, sigma)] for z in base]
    require(min(v * s for z in rest for v, s in zip(z, sigma)) > 0, "residual signs")
    pieces = [
        [eta / delta * (100 * s + r * i + t * j) for s, i, j in zip(sigma, x, y)]
        for r in (-1, 1)
        for t in (-1, 1)
    ]
    for b, z in zip(base, rest):
        for i, v in enumerate(b):
            require(
                (1 - delta) * z[i] + delta * sum(g[i] for g in pieces) / 4 == v,
                "period mean",
            )
    cap = max(abs(v) for z in base for v in z)
    # Two translated colors per cell. At each cut a primitive is bounded
    # by twice the absolute integral of the base on one period. All pieces
    # at a cell have one sign and their mean equals the base there.
    err = 2 * len(a) * 2 * cap / (4 * periods)
    require(err < min(deficits) / 4, "interior first variation")
    q = 15000 * eta**2 / (2 * delta)

    def corrected(k):
        return (
            (sum(ac(z, k) for z in base) + (1 - delta) * sum(ac(z, k) for z in rest))
            / 4
            + delta * sum(ac(z, k) for z in pieces) / 8
            - q * G[k]
        )

    require(min(corrected(k) for k in Z) > 0, "strict aligned improvement")
    print("corrected zero-knot margins", [str(corrected(k)) for k in Z])
    print("middle-half margin", min(deficits) / 4, "error bound", err)


if __name__ == "__main__":
    constants()
    check()
