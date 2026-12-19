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


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def check_moments(a, k):
    """Visit each induced square once, using exact neighbor-set intersections."""
    n = len(a)
    adj = [sum(1 << int(j) for j in np.flatnonzero(row)) for row in a]

    def between(x, y):
        return sum((adj[i] & y).bit_count() for i in bits(x))

    count = refined = 0
    incidence = [[0, 0, 0] for _ in adj]
    adjacent = turns = paired_triples = double_prisms = 0
    same = opposite = 0
    for i in range(n):
        for j in range(i + 1, n):
            if a[i, j]:
                continue
            x, y = bits(adj[i] & adj[j])
            if i > x:
                continue
            roots = (i, x, j, y)
            corners = sum(1 << v for v in roots)
            shell = adj[i] | adj[x] | adj[j] | adj[y]
            tips = [adj[u] & adj[v] for u, v in zip(roots, roots[1:] + roots[:1])]
            assert all(z.bit_count() == 1 for z in tips)
            caps = sum(tips)
            assert caps.bit_count() == 4
            ordinary = shell & ~(caps | corners)
            far = ((1 << n) - 1) ^ shell
            # The two lists record ordinary and exterior contacts per cap.
            rows = [adj[next(bits(t))] for t in tips]
            witnesses = [row & ordinary for row in rows]
            contacts = [row & far for row in rows]
            singles = doubles = 0
            for row in witnesses:
                assert not row & doubles
                doubles |= singles & row
                singles ^= row
            h = between(caps, caps) // 2
            marks = doubles.bit_count()
            assert not h * marks and singles.bit_count() == 8 - 4 * h - 2 * marks
            assert between(doubles, singles | doubles) == 0
            twice_edges = between(singles, singles)
            mark, alpha, beta = [], [], []
            mates = 0
            for u, root in enumerate(roots):
                first = witnesses[u]
                last = witnesses[u - 1]
                mark.append((first & last).bit_count())
                left = adj[roots[u - 1]] & first & singles
                right = adj[roots[(u + 1) % 4]] & last & singles
                alpha.append(between(left, right))
                beta.append(between(first, first) // 2)
                incidence[root][0] += mark[u]
                incidence[root][1] += alpha[u]
                incidence[next(bits(tips[u]))][2] += beta[u]
                fiber = adj[root] & singles
                mates += between(fiber, fiber) // 2
                triple = contacts[u - 2] & contacts[u - 1] & contacts[u]
                if tips[u - 2] & rows[u]:
                    paired_triples += triple.bit_count()
            across = sum(between(witnesses[u], witnesses[u + 2]) for u in range(2))
            assert twice_edges == 2 * (sum(alpha) + sum(beta) + mates + across)
            same += mates
            opposite += across
            double_prisms += h == 2
            adjacent += sum(mark[u] * mark[u - 1] for u in range(4))
            turns += sum(alpha[u] * (beta[u] + beta[u - 1]) for u in range(4))
            product_sum = 0
            for u in range(4):
                for v in range(u, 4):
                    value = between(contacts[u], contacts[v])
                    product_sum += value if u == v else 2 * value
                    if h == marks == 0:
                        base = 2 * k - 12 - (k - 6) * (u == v)
                        assert value == base + between(witnesses[u], witnesses[v])
            assert product_sum == 28 * (k - 6) + 2 * (18 - k) * h + 4 * marks + twice_edges
            count += 1
            refined += h == marks == 0
    assert 4 * count == n * (n - 1 - k)
    assert all(m == a == b and not m % 2 for m, a, b in incidence)
    assert 2 * adjacent == turns and paired_triples == 4 * double_prisms
    print("adjacent", adjacent, "paired triples", paired_triples,
          "same fiber", same, "opposite caps", opposite)
    print("squares", count, "four-column cases", refined,
          "diagonals", sum(m for m, _, _ in incidence) // 2)


if __name__ == "__main__":
    for graph_name, adjacency in examples(sys.argv[1]):
        verify(graph_name, adjacency)
        check_moments(adjacency, int(adjacency[0].sum()))
