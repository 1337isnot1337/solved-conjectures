"""Exact tests for the extraction and covariance identities in the small-entry proof."""
from itertools import combinations
from math import prod
from random import Random

import sympy as sp


def bernoulli_mass(x, indices, r):
    return sum(prod(x[i] if i in hit else 1 - x[i] for i in indices)
               for hit in combinations(indices, r)) if r >= 0 else 0


def extraction(x, b):
    n = len(x)
    indices = tuple(range(n))
    r = int(sum(x))
    assert sum(x) == r and 0 < r < n
    t = [1 - z for z in x]
    d = [u * v for u, v in zip(x, t)]
    m = sp.diag(*t)
    ident = sp.eye(n)
    u = sp.Matrix(b)
    a = ident / 4 + u * u.T / (2 * u.dot(u))
    y, z = sp.symbols("y z")
    # This is similar to the symmetric pencil with first coefficient sqrt(M) a sqrt(M).
    p = sp.Poly((m * (ident + (y - 1) * a) + z * sp.diag(*x)).det(method="berkowitz"), y, z)
    law = p.as_dict()
    assert sum(law.values()) == 1
    prob = sum(w for (i, j), w in law.items() if j == r)
    assert prob == bernoulli_mass(x, indices, r)
    ev = sum(i * w for (i, j), w in law.items())
    assert ev == (m * a).trace()
    assert sum((j - r) ** 2 * w for (i, j), w in law.items()) == sum(d)
    assert sum((i - ev) ** 2 * w for (i, j), w in law.items()) == ev - ((m * a) ** 2).trace()
    assert sum(i * (j - r) * w for (i, j), w in law.items()) == -(sp.diag(*d) * a).trace()

    pair = sp.zeros(n)
    q = 0
    for hit in combinations(indices, r):
        weight = prod(x[i] if i in hit else t[i] for i in indices)
        kept = [i for i in indices if i not in hit]
        v = sp.Matrix([int(i in kept) for i in indices])
        pair += weight * v * v.T / prob
        q += weight * (sp.eye(n - r) + (y - 1) * a.extract(kept, kept)).det(method="berkowitz")
    assert sp.Poly(q, y) == sp.Poly(sum(w * y ** i for (i, j), w in law.items() if j == r), y)
    rho = pair.diagonal().T
    for i in indices:
        rest = [k for k in indices if k != i]
        assert prob * (rho[i] - t[i]) == d[i] * (
            bernoulli_mass(x, rest, r) - bernoulli_mass(x, rest, r - 1))
    for i, j in combinations(indices, 2):
        rest = [k for k in indices if k not in (i, j)]
        val = pair[i, j] - t[i] * rho[j] - t[j] * rho[i] + t[i] * t[j]
        assert prob * val == d[i] * d[j] * (
            bernoulli_mass(x, rest, r) - 2 * bernoulli_mass(x, rest, r - 1)
            + bernoulli_mass(x, rest, r - 2))
    mu = sum(i * w for (i, j), w in law.items() if j == r) / prob
    var = sum((i - mu) ** 2 * w for (i, j), w in law.items() if j == r) / prob
    diag = a.diagonal().T
    assert mu == rho.dot(diag)
    assert var == (mu - (pair.multiply_elementwise(a) * a).trace()
                   + diag.dot((pair - rho * rho.T) * diag))
    assert sum(x[i] * t[i] * t[j] * a[i, j] ** 2
               for i in indices for j in indices) == (sp.diag(*d) * a * m * a).trace()


def gaussian(a, labels):
    n = len(labels)
    h = max(labels) + 1
    u = sp.Matrix(n, h, lambda i, j: int(labels[i] == j))
    f = sp.eye(n) - u * (u.T * u).inv() * u.T
    g = a * a.T
    d = sp.diag(*g.diagonal())
    e = d / 64
    k = sp.eye(n) - g
    H = k + e
    w = u.T * H * u
    assert all(v <= 512 for v in w.inv().diagonal())
    assert w.det() == (u.T * u).det() * H.det() * (f * H.inv() * f + sp.eye(n) - f).det()
    j = k + g * e
    c = j.inv() * g
    assert c.T == c
    assert j.det() == (sp.eye(n) - e).det() * (k + e * (sp.eye(n) - e).inv()).det()
    assert (sp.eye(n) + 2 * c).det() * j.det() == (sp.eye(n) + g + g * e).det()
    assert c * (sp.eye(n) + c).inv() == (sp.eye(n) + g * e).inv() * g
    assert (H.inv() - c).is_positive_semidefinite


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    rng = Random(5602)
    samples = [[1, 1], [1, 2, 3], [3, 3, 3, 3], [1, 2, 5, 4], [1, 4, 3, 9, 3],
               [1, 1, 99, 99], [1, 2, 2, 95, 99, 1], [3, 1, 2, 4, 3, 5]]
    scales = [2, 6, 6, 6, 10, 100, 100, 6]
    for vals, scale in zip(samples, scales):
        for _ in range(2):
            extraction([sp.Rational(i, scale) for i in vals], [rng.randrange(1, 7) for i in vals])
    print(2 * len(samples), "pencil tests including noncommuting cases passed", flush=True)
    count = 0
    for labels in [[0, 0, 1], [0, 1, 2, 2, 2], [0, 0, 1, 2, 2, 2, 2]]:
        n = len(labels)
        flat = sp.ones(n) / n
        block = sp.Matrix(n, n, lambda i, j: sp.Rational(int(labels[i] == labels[j]), labels.count(labels[i])))
        a = sp.zeros(n)
        for _ in range(5):
            for i, j in enumerate(rng.sample(range(n), n)):
                a[i, j] += sp.Rational(1, 5)
        for mat in (a, flat, block, sp.eye(n), (99 * block + flat) / 100):
            gaussian(mat, labels)
            count += 1
    print(count, "compression and tilted covariance tests passed")
