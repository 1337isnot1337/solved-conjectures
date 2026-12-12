"""Finite diagnostics for the written occupancy proof, using exact arithmetic."""

from fractions import Fraction as Q
from itertools import combinations
from math import factorial, prod


def check(n, edges, x):
    vertices = range(n)
    N = [{i} for i in vertices]
    for i, j in edges:
        N[i].add(j)
        N[j].add(i)
    independent = {}
    for mask in range(1 << n):
        I = frozenset(i for i in vertices if mask >> i & 1)
        if all(i not in I or j not in I for i, j in edges):
            independent[I] = prod(x[i] for i in I)
    Z = sum(independent.values())
    mean = Q(sum(w * len(I) for I, w in independent.items()), Z)
    variance = Q(sum(w * len(I)**2 for I, w in independent.items()), Z) - mean**2
    a = [Q(sum(w for I, w in independent.items() if N[i].isdisjoint(I)), Z)
         for i in vertices]
    q = [Q(1, 1 + sum(x[k] for k in N[i])) for i in vertices]
    threshold = sum(x[i] * q[i] for i in vertices)
    assert mean >= threshold
    assert (mean == threshold) == all(N[i] == N[j] for i, j in edges)

    correction = 0
    for i, j in edges:
        both = sum(w for I, w in independent.items() if (N[i] | N[j]).isdisjoint(I))
        correction += Q(x[i] * x[j] * both, Z) * (a[i] - a[j])**2
    squares = sum(x[i] * a[i]**2 for i in vertices)
    assert variance >= squares + correction

    U = {i for i in vertices if all(a[i] > a[j] for j in N[i] - {i})}
    if not edges or not all((i in U) != (j in U) for i, j in edges):
        return 0
    assert squares >= sum(x[i] * q[i]**2 for i in vertices)
    for j in set(vertices) - U:
        neighbors = N[j] - {j}
        dist = {}
        for I, w in independent.items():
            W = I & neighbors
            dist[W] = dist.get(W, 0) + Q(w, Z)
        c = 1 - dist[frozenset()]
        omega = {}
        for i in neighbors:
            u = dist[frozenset([i])] / (x[i] * a[i])
            assert u <= a[j] / a[i] < 1
            omega[i] = 1 / (1 - u)
        mass = moment = upper = 0
        for W, prob in dist.items():
            if len(W) < 2:
                continue
            B = 1 + sum(omega[i] - 1 for i in W)
            moved = sum(omega[i] / a[i] for i in W)
            E = B - a[j] * moved
            r = B / (moved + (1 + x[j]) * E)
            mass += prob * B
            moment += prob * moved
            upper += prob * E * r * (r + a[j])
            for i in W:
                cap = a[i] / (1 + (1 + x[j]) * (a[i] - a[j]))
                assert E * r * (r + a[j]) <= omega[i] * (1 - a[j] / a[i]) * cap * (cap + a[j])
        assert mass == c and moment == sum(x[i] for i in neighbors)
        assert q[j]**2 - a[j]**2 <= upper
    return 1


def main():
    assert sum(Q(11, 10)**i / factorial(i) for i in range(6)) > 3
    assert sum(Q(9, 40)**i / factorial(i) for i in range(3)) > Q(5, 4)
    k = Q(11, 16)
    assert 4*k - 3 + (2*k*k + 2*k - 2)/2 + k*k/4 == Q(29, 1024)
    count = oriented = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            for x in ([1] * n, [2**i for i in range(n)], [1, 7, 1, 23, 3][:n]):
                oriented += check(n, edges, x)
                count += 1
    for left, right in [(2, 6), (3, 4), (5, 5)]:
        n = left + right
        edges = [(i, j) for i in range(left) for j in range(left, n)]
        for u, v in [(1, 1), (100, 2), (3, 97), (8, 13)]:
            oriented += check(n, edges, [u]*left + [v]*right)
            count += 1
    print(count, "weighted cases,", oriented, "nonempty ordered bipartite cases")


if __name__ == "__main__":
    main()
