"""Check the basis-exchange tests on exact rational examples with SymPy."""

from itertools import combinations, product

from sympy import Matrix, Rational as Q, diag, eye, zeros


def positive(matrix):
    """Sylvester's criterion on a symmetric matrix."""
    assert matrix.is_symmetric()
    return all(matrix[:i, :i].det() > 0 for i in range(1, matrix.rows + 1))


def check(name, B, U, V, p):
    """Compare the direct switched gap to the form on the kernel complement."""
    m, n = B.shape
    size, h = m + n, U.cols
    assert U.T * U == V.T * V == eye(h)
    assert B * V == U and B.T * U == V
    assert sum(p) < 1 and all(t > 0 for t in p)

    M = eye(size)
    M[:m, m:] = -B
    M[m:, :m] = -B.T
    S = U.col_join(V)
    P = S * S.T / 2
    assert M * S == zeros(size, h) and positive(M + P)
    F = (M + P).inv() - P - eye(size) + diag(*p)
    assert (F * M).trace() == sum(p) - h

    good = total = 0
    for left in combinations(range(m), h):
        A = U.extract(left, range(h))
        if A.det() == 0:
            continue
        for right in combinations(range(n), h):
            D = V.extract(right, range(h))
            if D.det() == 0:
                continue
            # These columns parameterize precisely the supported vectors
            # (x,-y) with U^T x = V^T y.
            K = eye(size)[:, list(left)] * A.T.inv()
            K -= eye(size)[:, [m+j for j in right]] * D.T.inv()
            assert S.T * K == zeros(h, h)
            H = eye(m) - B * B.T
            for i in left:
                H[i, i] -= 1 / (1 - p[i])
            for j in right:
                H += B[:, j] * B[:, j].T / p[m+j]
            strict = positive(H)
            assert positive(-K.T * F * K) == strict
            total += 1
            good += int(strict)
    print(f"{name}: {good} improving out of {total} eligible exchanges")
    return F, good


def main():
    u = Matrix([1, 2, 2]) / 3
    x = Matrix([0, -1, 1])
    v = Matrix([3, 4]) / 5
    y = Matrix([4, -3]) / 5
    A = u * v.T + x * y.T / 8
    T = u * u.T + Q(49, 100) * x * x.T
    assert min(A) > 0 and T[0, 1] * T[1, 2] * T[2, 0] < 0
    Z = Matrix([[2, 2], [-2, 1], [1, -2]]) / 3
    P = Z * Z.T
    assert P == eye(3) - u * u.T
    for name, B, U, V in (
        ("Positive", A, u, v),
        ("Two norm-one components", diag(A, A), diag(u, u), diag(v, v)),
        ("Mixed signs", T, u, u),
        ("Mixed signs and a repeated norm", P + u * u.T / 3, Z, Z),
        ("Projection", P, Z, Z),
    ):
        n = B.rows + B.cols
        p = [Q(99 * i, 50 * n * (n + 1)) for i in range(1, n + 1)]
        _, good = check(name, B, U, V, p)
        assert good > 0

    u, v = Matrix([3, 4]) / 5, Matrix([4, 3]) / 5
    x, y = Matrix([-4, 3]) / 5, Matrix([-3, 4]) / 5
    B = u * v.T + Q(99, 100) * x * y.T
    F, good = check("One-exchange obstruction", B, u, v, [Q(1, 5)] * 4)
    assert good == 0
    costs = zeros(2)
    for i, j in product(range(2), repeat=2):
        z = eye(4)[:, i] / u[i] - eye(4)[:, 2+j] / v[j]
        costs[i, j] = (z.T * F * z)[0]
    a = Q(111989, 7164)
    assert costs == Matrix([[a, Q(3169, 9)], [111, a]])
    # Use the original weights and columns for an independent direct test.
    G = eye(2).row_join(2 * B)
    for pair in combinations(range(4), 2):
        selected = G[:, list(pair)]
        gap = selected * selected.T - G * G.T / 4
        assert positive(gap) == (pair == (2, 3))


if __name__ == "__main__":
    main()
