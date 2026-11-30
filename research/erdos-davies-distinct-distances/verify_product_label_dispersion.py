"""Exact sanity checks for product cells and odd-group matrix rank."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from random import Random


def compose(a, b):
    return tuple(a[b[i]] for i in range(3))


def inverse(a):
    return tuple(a.index(i) for i in range(3))


def rank(mat):
    m = [list(map(Fraction, row)) for row in mat]
    k = 0
    for j in range(len(m[0])):
        p = next((i for i in range(k, len(m)) if m[i][j]), None)
        if p is None:
            continue
        m[k], m[p] = m[p], m[k]
        for i in range(k+1, len(m)):
            if m[i][j]:
                f = m[i][j] / m[k][j]
                m[i] = [x-f*y for x, y in zip(m[i], m[k])]
        k += 1
        if k == len(m):
            break
    return k


def main():
    rng = Random(657)
    sn = list(permutations(range(3)))
    model_count = 0
    for n in range(3, 7):
        for _ in range(100):
            U = rng.sample(sn, n)
            V = rng.sample(sn, n)
            R = {u: x for x, u in enumerate(U)}
            T = {v: y for y, v in enumerate(V)}
            pts = rng.sample(list(product(range(7), repeat=2)), n)
            d = lambda x, y: sum((a-b)**2 for a, b in zip(pts[x], pts[y]))
            counts = Counter((compose(U[x], V[y]), d(x, y))
                             for x in range(n) for y in range(n) if x != y)
            total = sum(z*z for z in counts.values())
            direct = 0
            for s in sn:
                F = {x: R[u] for x in range(n)
                     if (u := compose(U[x], inverse(s))) in R}
                G = {y: T[v] for y in range(n)
                     if (v := compose(s, V[y])) in T}
                direct += sum(d(x, y) != 0 and d(x, y) == d(F[x], G[y])
                              for x in F for y in G)
            assert total == direct
            model_count += 1
    matrix_count = 0
    for m in range(3, 16, 2):
        for _ in range(20):
            f = [rng.randrange(1, 100) for _ in range(m)]
            S = sorted(rng.sample(range(m), rng.randrange((m+1)//2, m+1)))
            D = lambda i, j: 0 if i == j else f[(i+j) % m]
            s = S[0]
            centered = [[D(i, j)-D(i, s)-D(s, j) for j in S[1:]]
                        for i in S[1:]]
            assert rank(centered) >= len(S)-(m+1)//2
            matrix_count += 1
    print(f"{model_count} nonabelian models and {matrix_count} odd-group matrices passed")


if __name__ == "__main__":
    main()
