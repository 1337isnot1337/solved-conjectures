"""Exact cross-checks for walks.md and boundary.md. Python 3, standard library."""

from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def determinant(rows):
    a = [list(map(F, row)) for row in rows]
    n = len(a)
    value = F(1)
    for i in range(n):
        k = next((j for j in range(i, n) if a[j][i]), None)
        if k is None:
            return F(0)
        if i != k:
            a[i], a[k] = a[k], a[i]
            value *= -1
        value *= a[i][i]
        for k in range(i + 1, n):
            scale = a[k][i] / a[i][i]
            if scale:
                for j in range(i, n):
                    a[k][j] -= scale * a[i][j]
    return value


def neighbors(a):
    return [{j for j, w in enumerate(row) if w} for row in a]


def follow(adj, current):
    return {j for i in current for j in adj[i]}


def marks(a):
    adj = neighbors(a)
    n = len(a)
    marked = set()
    for i in range(n):
        level = {i}
        for _ in range(3):
            level = follow(adj, level)
            if i in level:
                marked.add(i)
    while True:
        old = marked.copy()
        for i in set(range(n)) - old:
            reach = {i}
            for _ in range(len(old) + 1):
                nxt = follow(adj, reach)
                if i in nxt:
                    marked.add(i)
                    break
                reach = nxt & old
        if marked == old:
            return marked


def check_walk_bounds(a, distances=True):
    n = len(a)
    I = range(n)
    adj = neighbors(a)
    W = [[{i}] for i in I]
    for i in I:
        for _ in range(3*n):
            W[i].append(follow(adj, W[i][-1]))
    gamma = next(k for k in range(1, 3*n) if all(len(w[k]) == n for w in W))
    if distances:
        assert len(marks(a)) == n
        for i, j in product(I, repeat=2):
            d = next(t for t in I if j in W[i][t])
            bound = (3*(n-1)-d)//2
            assert all(j in W[i][t] for t in range(bound, max(bound, gamma)))
    return gamma


def triangle_chain(n):
    a = [[0]*n for _ in range(n)]
    a[0][0], a[1][1] = 1, 2
    for i in range(n-1):
        a[i][i+1] = 1
    for i in range(2, n):
        a[i][i-2] = 1
    return a


def boundary(g):
    eps = F(1, 10**(2*g))
    c = factorial(g)*eps**g
    q = factorial(g-1)

    def Q(j, z):
        return prod(z-i for i in range(j+1, g))

    def H(z):
        return q*(z**g-prod(z-i*eps for i in range(1, g+1))-c)/z

    # Recover the coefficients by triangular interpolation at the high nodes.
    w = {}
    for j in range(g-1, 0, -1):
        z = F(j)
        w[j] = (H(z)-sum(v*Q(i, z) for i, v in w.items()))/Q(j, z)
        assert w[j] > 0
    n = 2*g-1
    a = [[F(0)]*n for _ in range(n)]
    for i in range(g-1):
        a[i][i+1] = 1
    a[g-1][0] = c
    for j in range(1, g):
        i = g-1+j
        a[g-2 if j == 1 else i-1][i] = 1
        a[i][i] = j
        a[i][0] = w[j]
    assert marks(a) == set(range(g, n))
    assert check_walk_bounds(a, distances=False) == 2*g
    intervals = [(scale*(i-F(1, 3)), scale*(i+F(1, 3)))
                 for scale, count in ((eps, g), (F(1), g-1))
                 for i in range(1, count+1)]
    assert len(intervals) == n
    assert all(0 < p[0] < p[1] < r[0] for p, r in zip(intervals, intervals[1:]))
    for ends in intervals:
        values = []
        for z in ends:
            val = determinant([[(z if i == j else 0)-a[i][j] for j in range(n)]
                               for i in range(n)])
            assert val == (z**g-c)*Q(0, z)-z*H(z)
            values.append(val)
        assert prod(values) < 0


def release_checks():
    # Only the directed supports of the chains are used here.
    for n in range(3, 33):
        assert check_walk_bounds(triangle_chain(n)) == 3*(n-1)//2
    print("30 triangle-chain supports passed, including all ordered pairs.")
    for g in (5, 7, 9):
        boundary(g)
    print("Boundary examples of orders 9, 13 and 17 passed direct determinant,")
    print("root interval, marking and exact index checks.")
    # Repeated positive and zero eigenvalues occur in these symmetric examples.
    for n in range(3, 18):
        a = [[int(i == j)+1 for j in range(n)] for i in range(n)]
        assert check_walk_bounds(a) == 1
        assert check_walk_bounds([[1]*n for _ in range(n)]) == 1
    print("30 repeated-spectrum and singular checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    release_checks()
