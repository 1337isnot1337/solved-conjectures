"""Exact checks of the interpolation weights, change of basis and trace in paths.md.

This exercises small paths, not the asymptotic mixing or the lower bound.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def require(condition):
    if not condition:
        raise ArithmeticError("identity failed")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True) if a and b)


def trans(A):
    return list(zip(*A, strict=True))


def mul(A, B):
    cols = trans(B)
    return [[dot(row, col) for col in cols] for row in A]


def identity(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


def add(A, B, factor=1):
    return [[x + factor * y for x, y in zip(a, b, strict=True)]
            for a, b in zip(A, B, strict=True)]


def gram(A):
    return mul(trans(A), A)


def positive(A):
    # Exact unpivoted elimination on a symmetric matrix.
    require(A == [list(row) for row in trans(A)])
    A = [[Q(a) for a in row] for row in A]
    for j, row in enumerate(A):
        require(row[j] > 0)
        for i in range(j + 1, len(A)):
            if A[i][j]:
                r = A[i][j] / row[j]
                for k in range(j + 1, len(A)):
                    A[i][k] -= r * row[k]


def check(m, signs):
    rng = Random(1000 * m + len(signs))
    b, N, T = len(signs), 4, 3 * m + 1
    h = [[Q((-1) ** ((i & j).bit_count()), 2) for i in range(N)]
         for j in range(N)]

    def orth():
        return [[rng.choice([-1, 1]) * v for v in row] for row in identity(N)]

    def basis():
        p = orth()
        rng.shuffle(p)
        return mul(p, h)

    D = [orth() for _ in signs]
    O = []
    for i, sign in enumerate(signs):
        left = [basis() for _ in range(m + 1)]
        # This forces L_i^T D_i R_i = sign I.
        end = [[sign * v for v in row] for row in left[0]]
        O.append(left + [identity(N)] * m + [D[i]]
                 + [basis() for _ in range(m - 1)] + [end])
    dim = (T + 1) * b * N
    I = identity(dim)
    Y = [[[] for _ in signs] for _ in range(T + 1)]
    for i, t in product(range(b), range(T + 1)):
        require(gram(O[i][t]) == identity(N))
        offset = (b * t + i) * N
        Y[t][i] = mul(O[i][t], I[offset:offset + N])
    # Work entirely in original coordinates.
    lam = Q(1, 100 * T * T)
    A = [[-lam * v for v in row] for row in I]
    for t in range(T):
        for i in range(b):
            for row in add(Y[t][i], Y[t + 1][i], -1):
                nz = [(j, v) for j, v in enumerate(row) if v]
                for j, u in nz:
                    for l, v in nz:
                        A[j][l] += u * v
    for t in [0, T]:
        for i, j, u in product(range(b), range(b), range(N)):
            A[(t * b + i) * N + u][(t * b + j) * N + u] += (
                int(i == j) - Q(1, b)) / T
    require(abs(sum(signs)) * 2 <= b)
    positive(A)

    def weighted(i, weights):
        v = [[0] * dim for _ in range(N)]
        for t, wt in enumerate(weights):
            if wt:
                v = add(v, Y[t][i], wt)
        return v

    def pairing(X, Z):
        return sum(dot(row, z) for row, z in zip(mul(X, A), Z, strict=True))

    f = [max(0, min(1, Q(2 * m + 1 - t, m))) for t in range(T + 1)]
    left = right = [[0] * dim for _ in range(N)]
    energy = mixed = 0
    for i in range(b):
        a = weighted(i, f)
        z = mul(D[i], weighted(i, [1 - t for t in f]))
        L, R = O[i][0], mul(D[i], O[i][T])
        left = add(left, mul(trans(L), a))
        right = add(right, mul(trans(R), z))
        energy += pairing(a, a) + pairing(z, z)
        mixed += 2 * pairing(a, mul(D[i], z))
    test = pairing(left, left) + pairing(right, right) + mixed
    require(test == -b * N * lam * (T + 1))
    require(energy <= Q(10 * b * N, T))
    print(f"order {dim}, endpoint norm {Q(abs(sum(signs)), b)}, trace {test}")


if __name__ == "__main__":
    check(1, [1, -1])
    check(2, [1, 1, -1])
    check(3, [1, 1, 1, -1])
