"""Check the complementary characteristic-polynomial and nullity identities.

Run with the eight-graph supplement from Djematene's Zenodo record 25077279.
Tested with numpy 2.5.5 and python-flint 0.9.0. No floating-point operations.
"""

from itertools import product
from math import isqrt
from pathlib import Path
import sys
from zipfile import ZipFile

from flint import fmpz_mat, fmpz_poly
import numpy as np


def examples(archive):
    words = list(product(range(3), repeat=2))
    yield "rook", np.array([[int(sum(x != y for x, y in zip(u, v)) == 1)
                             for v in words] for u in words], dtype=np.int64)
    with ZipFile(archive) as data:
        paths = sorted(path for path in data.namelist() if path.endswith(".edges"))
        assert len(paths) == 8
        for path in paths:
            a = np.zeros((243, 243), dtype=np.int64)
            for line in data.read(path).splitlines():
                i, j = map(int, line.split())
                assert 0 <= i < 243 and 0 <= j < 243 and a[i, j] == 0
                a[i, j] = a[j, i] = 1
            yield Path(path).stem, a


def rank(x):
    return fmpz_mat(x.tolist()).rank()


def identity(n):
    return np.eye(n, dtype=np.int64)


def verify(name, a):
    n = len(a)
    k = int(a[0].sum())
    assert np.array_equal(a, a.T) and not a.diagonal().any()
    assert ((a == 0) | (a == 1)).all() and (a.sum(0) == k).all()
    assert (a @ a + a == (k - 2) * identity(n) + 2).all()
    r = (isqrt(4 * k - 7) - 1) // 2
    s = -1 - r
    f = (-k - (n - 1) * s) // (r - s)
    g = n - 1 - f
    assert k + r * f + s * g == 0 and k == 2 - r * s

    j = next(j for j in range(1, n) if not a[0, j])
    x, y = map(int, np.flatnonzero(a[0] * a[j]))
    assert not a[x, y]
    roots = [0, x, j, y]
    c = a[roots].sum(0)
    visible = roots + np.flatnonzero(c == 0).tolist()
    boundary = [i for i in range(n) if i not in visible]
    m, w = len(visible), len(boundary)
    d = a[np.ix_(boundary, boundary)]
    M = a[np.ix_(visible, visible)]
    R = a[np.ix_(boundary, visible)]
    N = np.column_stack((np.ones(w, dtype=np.int64), R))

    ones = np.ones((1, m), dtype=np.int64)
    b = k - M.sum(0, keepdims=True)
    K = (k - 2) * identity(m) + 2 - M - M @ M
    gram = np.block([[np.array([[w]]), b], [b.T, K]])
    T = np.block([[np.array([[k]]), 2 * ones], [-ones.T, -identity(m) - M]])
    p = T @ T + T - (k - 2) * identity(m + 1)
    assert (gram == N.T @ N).all() and (d @ N == N @ T).all()
    assert (p[0] == 2 * gram[0]).all() and (p[1:] == -gram[1:]).all()
    assert (gram @ T == T.T @ gram).all()

    t = fmpz_poly([0, 1])
    left = fmpz_mat(T.tolist()).charpoly() * (t - r) ** f * (t - s) ** g
    right = fmpz_mat(d.tolist()).charpoly() * (t - r) ** m * (t - s) ** m
    assert left == right
    supported = []
    for eig, mult in [(r, f), (s, g)]:
        count = w - rank(np.column_stack((N, d - eig * identity(w))))
        assert m + 1 - rank(T - eig * identity(m + 1)) == m - mult + count
        supported.append(count)
    assert sum(supported) == w - rank(N)
    print(name, roots, "rank", rank(N), "supported", supported)


if __name__ == "__main__":
    for graph_name, adjacency in examples(sys.argv[1]):
        verify(graph_name, adjacency)
