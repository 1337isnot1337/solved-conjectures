"""Exact examples for the moving cuts and Gaussian powers in path-order.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb

from check_paths import add, identity, mul, positive, require, trans


def moment(j):
    value = 1
    for t in range(1, j + 1, 2):
        value *= t
    return 0 if j % 2 else value


def pairing(a, b, c):
    # Choose c cross pairs, then pair the remaining variables on each side.
    terms = comb(a, c) * comb(b, c) * moment(a - c) * moment(b - c)
    for j in range(1, c + 1):
        terms *= j
    return terms


def gaussian(k):
    denom = moment(k + 1) ** 2
    f, g = [], []
    for c in range(k + 2):
        f.append(Q(pairing(k, k, c), denom))
        g.append(Q(k*k*pairing(k-1, k-1, c) + 2*k*pairing(k-1, k+1, c)
                   + pairing(k+1, k+1, c), 4*k*denom))
    require(f[1] == 1 and not any(f[::2]))
    require(g[0] == Q(1, k) and not any(g[1::2]))
    require(sum(f) == Q(moment(2*k), denom))
    require(sum(f) <= sum(g) <= Q(2 ** (k + 1), k))


def scale(A, c):
    return [[x*c for x in row] for row in A]


def schur(A, keep):
    a = [list(row) for row in A]
    active = set(range(len(a)))
    for v in sorted(active - set(keep)):
        require(a[v][v] > 0)
        active.remove(v)
        for i in active:
            for j in active:
                a[i][j] -= a[i][v] * a[v][j] / a[v][v]
    return [[a[i][j] for j in keep] for i in keep]


def gap(length, lam):
    # sin(l theta) / sin(theta) for l=0,...,length.
    z = [Q(0), Q(1)]
    for _ in range(1, length):
        z.append(2*(1-lam)*z[-1] - z[-2])
    diag = 1 - lam - z[-2]/z[-1]
    return [[diag, -1/z[-1]], [-1/z[-1], diag]]


def cuts(T, left, right):
    n = T + 1
    lam = Q(1, 100*T*T)
    A = scale(identity(n), -2*lam)
    for i in range(T):
        for a, b in product(range(2), repeat=2):
            A[i+a][i+b] += 1 if a == b else -1
    A[0][0] += Q(1, T)
    positive(A)
    V = []
    for l, r in product(left, right):
        times = [0, l, r, T]
        D = scale(identity(4), Q(0))
        D[0][0], D[-1][-1] = Q(1, T)-lam, -lam
        for j in range(3):
            H = gap(times[j+1]-times[j], lam)
            for a, b in product(range(2), repeat=2):
                D[j+a][j+b] += H[a][b]
        require(schur(A, times) == D)
        S = schur(A, [l, r])
        require(S == schur(D, [1, 2]))
        positive(S)
        V.append([row for row in zip(identity(n)[l], identity(n)[r])])
    # Average the embeddings of a common form and compare to the covariance split.
    def average(maps):
        out = maps[0]
        for M in maps[1:]:
            out = add(out, M)
        return scale(out, Q(1, len(maps)))

    U = average(V)
    def embed(W, B):
        return mul(mul(W, B), trans(W))

    B = [[Q(2), Q(-1)], [Q(-1), Q(2)]]
    diag = scale(identity(2), Q(2))
    L = average([embed(W, B) for W in V])
    R = average([embed(add(W, U, -1), diag) for W in V])
    require(L == add(R, embed(U, B)))
    print("length", T, "knot pairs", len(V))


if __name__ == "__main__":
    for k in range(1, 64, 2):
        gaussian(k)
    print("32 odd powers through 63")
    cuts(11, range(1, 4), range(7, 10))
    cuts(23, range(4, 8), range(15, 20))
