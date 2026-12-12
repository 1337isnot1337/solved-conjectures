"""Check the partition, determinant and missing-power estimates with exact rationals."""
from itertools import combinations, product
from math import factorial, prod
from random import Random

import sympy as sp


# From research/minc/real-radius/verify_dense_spectral.py at 77a65eac4.
def per(matrix):
    states = {0: sp.Integer(1)}
    for i in range(matrix.rows):
        nxt = {}
        for mask, value in states.items():
            for j in range(matrix.cols):
                if mask & (1 << j):
                    continue
                key = mask | (1 << j)
                nxt[key] = nxt.get(key, 0) + value*matrix[i,j]
        states = nxt
    return states[(1 << matrix.rows)-1]


def is_tree(pairs, h):
    seen = {0}
    for _ in range(h-1):
        for i,j in pairs:
            if i in seen or j in seen:
                seen.update((i,j))
    return len(seen) == h


def tree_max(edges, vertices):
    return max(prod(1 + edges[e] for e in t)
               for t in combinations(edges, vertices - 1) if is_tree(t, vertices))


def check(a, row):
    n, h = a.rows, max(row) + 1
    r = [row.count(i) for i in range(h)]
    u = sp.Matrix(n, h, lambda i, j: int(row[i] == j))
    d = sp.diag(*r)
    g = a * a.T
    s = u.T * a
    w = s * s.T
    lap = d - w
    assert lap == u.T * (sp.eye(n) - g) * u and lap * sp.ones(h, 1) == sp.zeros(h, 1)
    v = u.T * g.diagonal().T
    H = sp.eye(n) - g + sp.diag(*g.diagonal())
    assert u.T * H * u == lap + sp.diag(*v)
    for size in range(1, h + 1):
        for subset in combinations(range(h), size):
            mass = sum(r[i] for i in subset)
            leakage = sum(lap[i, j] for i in subset for j in subset)
            assert mass * sum(v[i] for i in subset) >= mass - leakage
    labels = [max(range(h), key=lambda i: s[i, j]) for j in range(n)]
    used = sorted(set(labels))
    x = {(i, h + k): sum(s[i, j] for j in range(n) if labels[j] == b)
         for i in range(h) for k, b in enumerate(used)}
    for (i, t), mass in x.items():
        b = used[t - h]
        assert mass <= x[b, t]
        if i != b:
            assert mass <= h * w[i, b]
    diag = prod(1 + x[b, h + k] for k, b in enumerate(used))
    coarse = {(i, j): max([0] + [x[i, h + k] for k, b in enumerate(used) if b == j]
                          + [x[j, h + k] for k, b in enumerate(used) if b == i])
              for i, j in combinations(range(h), 2)}
    assert tree_max(x, h + len(used)) == diag * tree_max(coarse, h)
    gamma = sp.Rational(1, 8)
    p = sp.eye(h) - gamma * d.inv() * lap
    moments = {}
    for q in product(*(range(m + 1) for m in r)):
        ind = [i for i, m in enumerate(q) for _ in range(m)]
        z = per(p.extract(ind, ind)) / prod(factorial(m) for m in q)
        for i in range(h):
            if q[i]:
                prev = q[:i] + (q[i] - 1,) + q[i + 1:]
                assert z >= (1 - gamma) * moments[prev]
        moments[q] = z
    return len(moments), len(used) < h


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    rng = Random(5612)
    count = moments = omitted = 0
    for row in [[0], [0, 0, 1], [0, 1, 2, 2, 2], [0, 0, 1, 2, 2, 2, 2]]:
        n = len(row)
        flat = sp.ones(n) / n
        block = sp.Matrix(n, n, lambda i, j: sp.Rational(int(row[i] == row[j]), row.count(row[i])))
        mats = [flat, block, sp.eye(n), (99 * block + flat) / 100]
        for _ in range(4):
            a = sp.zeros(n)
            for _ in range(6):
                for i, j in enumerate(rng.sample(range(n), n)):
                    a[i, j] += sp.Rational(1, 6)
            mats.append(a)
        for a in mats:
            m, o = check(a, row)
            count += 1
            moments += m
            omitted += o
    print(f"{count} partition tests, {omitted} with absent labels, {moments} Gaussian moments passed")
