#!/usr/bin/env python3
"""Finite checks for the low-rank construction. Standard library and numpy.

1. The arithmetic lemma: the recursion keeps both identities.
2. Explicit examples with values {1,2} and {2,3,4}: the matrix lies in the
   ensemble, and its rank is at most the bound proved in FEW-VALUES.md. Two ranks are
   exact modulo 32749. The largest example uses floating-point eigenvalues.
"""
from itertools import combinations
from math import gcd, prod
import numpy as np


def factor(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            q = 1
            while n % p == 0:
                n //= p
                q *= p
            out.append(q)
        p += 1
    if n > 1:
        out.append(n)
    return out


def check_cuts(a, cuts, ell):
    for i, x in enumerate(a):
        assert x * prod(q for s, q in cuts if i not in s) == ell
    for i, j in combinations(range(len(a)), 2):
        sep = prod(q for s, q in cuts if (i in s) != (j in s))
        assert (a[i] - a[j]) ** 2 * sep == a[i] * a[j]


def step(a, cuts, ell, powers):
    x = prod(powers)
    big = ell * x
    e = [1 + big // y for y in a]
    new_a = [big] + [y + big for y in a]
    new_cuts = [({0} | {i + 1 for i in s}, q) for s, q in cuts]
    new_cuts += [({0}, q) for q in powers]
    for i, w in enumerate(e):
        new_cuts += [({i + 1}, q) for q in factor(w)]
    return new_a, new_cuts, big * prod(e)


def plane(p):
    pts = [(1, y, z) for y in range(p) for z in range(p)]
    pts += [(0, 1, z) for z in range(p)] + [(0, 0, 1)]
    return np.array([[int(sum(s * t for s, t in zip(u, v)) % p == 0) for v in pts] for u in pts],
                    dtype=np.int64)


def rank_mod(m, p=32749):
    m = np.array(m % p, dtype=np.int64)
    r, (rows, cols) = 0, m.shape
    for c in range(cols):
        piv = np.flatnonzero(m[r:, c])
        if piv.size == 0:
            continue
        k = r + int(piv[0])
        if k != r:
            m[[r, k]] = m[[k, r]]
        m[r, c:] = m[r, c:] * pow(int(m[r, c]), -1, p) % p
        nz = r + 1 + np.flatnonzero(m[r + 1:, c])
        if nz.size:
            m[nz, c:] = (m[nz, c:] - np.outer(m[nz, c], m[r, c:])) % p
        r += 1
        if r == rows:
            break
    return r


def paley(p):
    """Symmetric design of order (p + 1) / 4 from the quadratic residues, p = 3 mod 4."""
    sq = {x * x % p for x in range(1, p)}
    return np.array([[int((y - x) % p in sq) for y in range(p)] for x in range(p)], dtype=np.int64)


def build(a, cuts, mats):
    size = prod(x.shape[0] for x in mats)
    one = np.ones((size, size), dtype=np.int64)
    blocks = []
    for i, x in enumerate(a):
        row = []
        for j, y in enumerate(a):
            if i == j:
                row.append(x * (one - np.eye(size, dtype=np.int64)))
                continue
            b = np.ones((1, 1), dtype=np.int64)
            for (s, _), m in zip(cuts, mats):
                f = m if i in s and j not in s else m.T if j in s and i not in s else np.eye(len(m), dtype=np.int64)
                b = np.kron(b, f)
            row.append(max(x, y) * one - abs(x - y) * b)
        blocks.append(row)
    return np.block(blocks), size


def recursion():
    a, cuts, ell = [1], [], 1
    check_cuts(a, cuts, ell)
    for powers in ([2], [3, 4], [5, 7]):
        a, cuts, ell = step(a, cuts, ell, powers)
        check_cuts(a, cuts, ell)
        print("recursion", a, "cuts", len(cuts))


def example(a, cuts, mats, method):
    for (_, q), w in zip(cuts, mats):
        v = len(w)
        g = w @ w.T - q * np.eye(v, dtype=np.int64)
        assert (g == g[0, 0]).all() and (w.T @ w == w @ w.T).all()
    for i, j in combinations(range(len(a)), 2):
        sep = prod(q for s, q in cuts if (i in s) != (j in s))
        assert (a[i] - a[j]) ** 2 * sep == a[i] * a[j]
    m, size = build(a, cuts, mats)
    val = np.repeat(np.array(a), size)
    n = len(val)
    assert (m == m.T).all() and not m.diagonal().any()
    assert ((m == val[:, None]) | (m == val[None, :]) | np.eye(n, dtype=bool)).all()
    good = prod(len(w) - 1 for w in mats)
    bound = len(a) + good + len(a) * (size - good)
    if method == "modular":
        r, note = rank_mod(m), "rank mod 32749"
    else:
        ev = np.sort(np.abs(np.linalg.eigvalsh(m.astype(float))))
        r = int((ev > 1e-6).sum())
        note = "numerical rank (gap %.1e to %.3f)" % (ev[n - r - 1], ev[n - r])
    print("values", a, "orders", [q for _, q in cuts], "n", n, note, r, "ratio %.6f" % (r / n), "proved bound", bound, flush=True)
    assert r <= bound


def main():
    recursion()
    fano, three = plane(2), plane(3)
    example([1, 2], [({1}, 2)], [fano], "modular")
    example([2, 3, 4], [({2}, 2), ({1}, 6)], [fano, paley(23)], "modular")
    example([2, 3, 4], [({0, 2}, 2), ({2}, 2), ({1}, 3)], [fano, fano, three], "float")
    print("all checks passed")


if __name__ == "__main__":
    main()
