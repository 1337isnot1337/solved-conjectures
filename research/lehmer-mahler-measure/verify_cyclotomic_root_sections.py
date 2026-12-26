#!/usr/bin/env python3
"""Exact controls for cyclotomic-root-sections.md; standard library only.

Checks full polynomial identities, not floating-point root samples.
The analytic uniform bounds and classification dependencies are proved
or cited in the companion note. Polynomial coefficients ascend.
"""

from fractions import Fraction as Q
from itertools import combinations, product as cartesian_product

if not __debug__:
    raise RuntimeError("Run the exact root-section checks with Python assertions enabled.")

from verify_tensor_geometry import (
    LEHMER, eval_poly, identity, matmul, matpow, trace,
    signature, transform_trace_polynomial, transpose,
)


def add(a, b):
    out = [0] * max(len(a), len(b))
    for p in (a, b):
        for i, value in enumerate(p):
            out[i] += value
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out)


def product(*polynomials):
    out = (1,)
    for p in polynomials:
        new = [0] * (len(out) + len(p) - 1)
        for i, x in enumerate(out):
            for j, y in enumerate(p):
                new[i + j] += x * y
        out = tuple(new)
    return out


def characteristic(a):
    """Newton identities over Q, including nonintegral intermediate traces."""
    n = len(a)
    power, sums = identity(n), [n]
    for _ in range(n):
        power = matmul(power, a)
        sums.append(trace(power))
    elementary = [Q(1)]
    for j in range(1, n + 1):
        elementary.append(sum(
            (-1) ** (i - 1) * elementary[j - i] * sums[i]
            for i in range(1, j + 1)
        ) / j)
    return tuple((-1) ** j * elementary[j] for j in range(n, -1, -1))


def principal(a, vertices):
    return [[a[i][j] for j in vertices] for i in vertices]


def row_gram(a):
    return [[sum(x * y for x, y in zip(r, s)) for s in a] for r in a]


def check_graph_operations():
    # Four pairwise anticommuting symmetric signed cube directions.
    m = [[0] * 16 for _ in range(16)]
    for v in range(16):
        for bit in range(4):
            w = v ^ (1 << bit)
            m[v][w] = (-1) ** ((v & ((1 << bit) - 1)).bit_count())
    assert m == transpose(m)
    assert matmul(m, m) == [[4 * x for x in row] for row in identity(16)]
    assert characteristic(m) == product(*([(-4, 0, 1)] * 8))
    left = [v for v in range(16) if v.bit_count() % 2 == 0]
    right = [v for v in range(16) if v.bit_count() % 2 == 1]

    cases = (([0], 0), ([0, 1, 3], 0), ([0, 1, 2, 4, 8], 0),
             ([0, 1, 3, 7, 15], 3))
    for vertices, root in cases:
        a = principal(m, vertices)
        ar = principal(m, [v for v in vertices if v != root])
        complement = [v for v in range(16) if v not in vertices]
        d = principal(m, complement)
        e = principal(m, complement + [root])
        # f_E = 1 / ((x^2 - 4) f_A), including all cancelling factors.
        assert product(characteristic(d), (-4, 0, 1), characteristic(ar)) \
            == product(characteristic(e), characteristic(a))

        # Keep the marked vertex in the first bipartition.
        rows, columns = (left, right) if root in left else (right, left)
        selected_rows = [v for v in rows if v in vertices]
        selected_columns = [v for v in columns if v in vertices]
        other_columns = [v for v in columns if v not in vertices]
        d0 = [[m[i][j] for j in selected_columns] for i in selected_rows]
        d1 = [[m[i][j] for j in other_columns] for i in selected_rows]
        gram0, gram1 = row_gram(d0), row_gram(d1)
        n = len(selected_rows)
        b0 = [[gram0[i][j] - 2 * int(i == j) for j in range(n)]
              for i in range(n)]
        b1 = [[gram1[i][j] - 2 * int(i == j) for j in range(n)]
              for i in range(n)]
        assert b1 == [[-x for x in row] for row in b0]
        r = selected_rows.index(root)
        p0, p1 = characteristic(b0), characteristic(b1)
        keep = [i for i in range(n) if i != r]
        q0, q1 = characteristic(principal(b0, keep)), \
            characteristic(principal(b1, keep))
        neg_p0 = tuple((-1) ** i * x for i, x in enumerate(p0))
        neg_q0 = tuple((-1) ** i * x for i, x in enumerate(q0))
        # F_1(y) = -F_0(-y), checked as a full rational identity.
        assert add(product(q1, neg_p0), product(p1, neg_q0)) == (0,)
    print("Verified complementary rooted minors and both sign/orientation operations.")


def check_norm_six_pencil():
    gram = [[(1, 1, 1, 5)[i] * int(i == j) for j in range(4)]
            for i in range(4)]
    r = [[0] * 4 for _ in range(4)]
    for i in range(3):
        r[(i + 1) % 3][i] = 1
    r[3][3] = -1
    assert matmul(matmul(transpose(r), gram), r) == gram
    assert matpow(r, 6) == identity(4)
    t = [1, 0, 0, 1]
    rt = [row[0] for row in matmul(r, [[x] for x in t])]
    u = [x + y for x, y in zip(t, rt)]
    dt = matmul([t], gram)[0]
    du = matmul([u], gram)[0]
    assert sum(x * y for x, y in zip(dt, t)) == 6
    assert sum(x * y for x, y in zip(dt, rt)) == -5
    assert sum(x * y for x, y in zip(du, u)) == 2

    c = [[0] * 6 for _ in range(6)]
    j = [[0] * 6 for _ in range(6)]
    c[0][1] = c[1][0] = 1
    c[1][1] = 3
    j[0][1] = j[1][0] = -1
    c[1][2:] = matmul([dt], r)[0]
    for i in range(4):
        c[i + 2][1] = t[i]
        c[i + 2][2:] = r[i]
        j[i + 2][2:] = gram[i]
    assert matmul(matmul(transpose(c), j), c) == j
    assert [matpow(c, h)[1][0] for h in (1, 2, 3)] == [1, 3, 5]
    expected_c = (1, -2, 1, -2, 1, -2, 1)
    assert characteristic(c) == expected_c

    inverse = matpow(r, 5)
    s = [[r[i][j] + inverse[i][j] for j in range(4)] for i in range(4)]
    ht = [[s[i][j] + Q(t[i] * dt[j], 2) for j in range(4)] for i in range(4)]
    hp = [[0] * 5 for _ in range(5)]
    metric = [[0] * 5 for _ in range(5)]
    hp[0][0], metric[0][0] = 1, 2
    hp[0][1:] = [Q(x, 2) for x in du]
    for i in range(4):
        hp[i + 1][0] = u[i]
        hp[i + 1][1:] = s[i]
        metric[i + 1][1:] = gram[i]
    assert matmul(transpose(hp), metric) == matmul(metric, hp)
    cubic = (2, -2, -2, 1)
    assert transform_trace_polynomial(expected_c) == cubic
    assert characteristic(ht) == product((1, 1), cubic)
    assert characteristic(hp) == product((2, 1), characteristic(ht))

    # An actual marked integer symmetric realization:
    # B=2I-J_3 has F(y)=y/((y-2)(y+1)), the same marked F as this cusp.
    b = [[2 * int(i == j) - 1 for j in range(3)] for i in range(3)]
    assert characteristic(b) == product((-2, 1), (-2, 1), (1, 1))
    assert characteristic(principal(b, [1, 2])) == (0, -2, 1)
    hint = [[1, 1, 0, 0]] + [
        [int(i == 0)] + b[i] for i in range(3)
    ]
    assert characteristic(hint) == product((-2, 1), cubic)
    rank_one = [row[:] for row in b]
    rank_one[0][0] += 1
    assert characteristic(rank_one) == product((-2, 1), (-2, -2, 1))
    print("Verified the (1,3,5) cusp, complete trace pencil, and actual integer transfer.")


def bounds(y):
    l3, l4 = y ** 3 - 3 * y, y ** 4 - 4 * y ** 2 + 2
    u2, u3 = y ** 2 - 1, y ** 3 - 2 * y
    return (
        u3 / (l4 + 1),
        u2 * (1 / (l3 + 1) + 1 / ((l3 + 1) ** 2 * (l3 + 2))),
        u2 / l3,
    )


def check_path_sections():
    for k in (1, 3, 5, 7, 8):
        # k=8 tests equality at the negative endpoint; the theorem uses odd k.
        n = 2 * k - 1
        path = [[int(abs(i - j) == 1) for j in range(n)] for i in range(n)]
        root = k - 1
        p = characteristic(path)
        q = characteristic(principal(path, [i for i in range(n) if i != root]))
        assert eval_poly(q, 2) / eval_poly(p, 2) == Q(k, 2)
        assert eval_poly(q, -2) / eval_poly(p, -2) == -Q(k, 2)

        # Glue the marked cyclotomic B=[2] to the path center by one edge.
        h = [[0] * (n + 1) for _ in range(n + 1)]
        h[0][0] = 2
        h[0][root + 1] = h[root + 1][0] = 1
        for i in range(n):
            h[i + 1][1:] = path[i]
        expected = add(product((-2, 1), p), tuple(-x for x in q))
        assert characteristic(h) == expected
        lower = [[h[i][j] + 2 * int(i == j) for j in range(n + 1)]
                 for i in range(n + 1)]
        upper = [[h[i][j] - 2 * int(i == j) for j in range(n + 1)]
                 for i in range(n + 1)]
        assert signature(lower) == ((n, 0, 1) if k == 8 else (n + 1, 0, 0))
        assert signature(upper) == (1, n, 0)

    x = Q(20001, 10000)
    previous, current = Q(2), x
    for _ in range(2, 8):
        previous, current = current, x * current - previous
    assert current == Q(20049019602940210007700140001, 10 ** 28)
    assert current < Q(101, 50)
    assert Q(1, 50) - Q(6, 10000) == Q(97, 5000) > 0
    assert eval_poly(LEHMER, Q(7, 6)) == -Q(13481789, 60466176)
    assert Q(7, 6) + Q(6, 7) - Q(101, 50) == Q(2, 525) > 0

    # Nonvacuous (1,2,2) cusp: positive K of determinant 7 and a swap R.
    gram = [[4, -3], [-3, 4]]
    r, t = [[0, 1], [1, 0]], [1, 0]
    u = [1, 1]
    assert signature(gram) == (2, 0, 0)
    assert matmul(matmul(transpose(r), gram), r) == gram
    assert matmul(matmul([u], gram), [[x] for x in u]) == [[2]]
    assert matmul(r, [[x] for x in u]) == [[x] for x in u]
    c = [[0, 1, 0, 0], [1, 2, -3, 4], [0, 1, 0, 1], [0, 0, 1, 0]]
    lorentz = [[0, -1, 0, 0], [-1, 0, 0, 0],
               [0, 0, 4, -3], [0, 0, -3, 4]]
    assert matmul(matmul(transpose(c), lorentz), c) == lorentz
    assert [matpow(c, j)[1][0] for j in (1, 2, 3)] == [1, 2, 2]
    assert characteristic(c) == (1, -2, 1, -2, 1)
    # F=1/(y-2); gluing B=[2] to the isolated path vertex solves F=y.
    assert characteristic([[0, 1], [1, 2]]) \
        == transform_trace_polynomial(characteristic(c)) == (-1, -2, 1)
    print("Verified centered-path transfer, both spectral ends, and the (1,2,2) cusp.")


def check_root_filter_identities():
    # In Z[X,Y], encode S=X+X^-1 by clearing X^2. The lists below
    # are the coefficients at Y^0,Y^1,Y^2 of X^2(A(Y)-A(S)).
    # The quotient (A(Y)-A(S))/(Y-S)=Y+S+linear then holds before
    # specializing X to any rotation, in arbitrary rank or period.
    def multiple(c, poly):
        return tuple(c * value for value in poly)

    x = (0, 1)
    xs = (1, 0, 1)
    x2 = product(x, x)
    for h, linear, constant in (((1, 1, 1), 2, 1), ((1, 0, 1), 0, 0)):
        a_s = add(add(product(xs, xs), multiple(linear, product(x, xs))),
                  multiple(constant, x2))
        assert product(h, tuple(reversed(h))) == a_s
        numerator = (add(multiple(constant, x2), multiple(-1, a_s)),
                     multiple(linear, x2), x2)
        right_constant = add(xs, multiple(linear, x))
        expanded = (multiple(-1, product(xs, right_constant)),
                    add(product(x, right_constant), multiple(-1, product(xs, x))), x2)
        # Trim the formal zero coefficient in the second example.
        assert all(add(lhs, (0,)) == add(rhs, (0,)) for lhs, rhs in zip(numerator, expanded))

    cases = (
        (4, [1, -2, 1, 0], 3, -4, 0, True),
        (5, [1, -1, -1, 1, 0], 2, -1, -3, False),
    )
    for n, t, q, a1, a2, phi3 in cases:
        r = [[0] * n for _ in range(n)]
        for i in range(n - 1):
            r[i + 1][i] = 1
        r[0][-1] = -1
        assert matpow(r, n) == [[-x for x in row] for row in identity(n)]
        assert matmul(transpose(r), r) == identity(n)
        rt = [row[0] for row in matmul(r, [[x] for x in t])]
        rrt = [row[0] for row in matmul(r, [[x] for x in rt])]
        assert sum(x * x for x in t) == 2 * q
        assert sum(x * y for x, y in zip(t, rt)) == a1
        assert sum(x * y for x, y in zip(t, rrt)) == a2
        w = [t[i] + rrt[i] + (rt[i] if phi3 else 0) for i in range(n)]
        assert sum(x * x for x in w) == 2
        s = [[r[i][j] + r[j][i] for j in range(n)] for i in range(n)]
        ht = [[s[i][j] + Q(t[i] * t[j], 2) for j in range(n)] for i in range(n)]
        hw = [[s[i][j] + Q(w[i] * w[j], 2) for j in range(n)] for i in range(n)]
        p = characteristic(s)
        nt = add(p, tuple(-x for x in characteristic(ht)))
        nw = add(p, tuple(-x for x in characteristic(hw)))
        multiplier = (1, 2, 1) if phi3 else (0, 0, 1)
        correction = (2 * q + a1, q) if phi3 else (a1, q)
        assert nw == add(
            product(multiplier, nt),
            tuple(-x for x in product(correction, p)),
        )
        # These rotations are algebraic controls, not claimed hyperbolic examples.
        assert signature([[2 * int(i == j) - ht[i][j] for j in range(n)]
                          for i in range(n)])[1] == 0
    x = Q(20001, 10000)
    assert x ** 2 - 2 == Q(200040001, 10 ** 8) < Q(101, 50)
    assert x ** 2 - x < x ** 2 - 2
    print("Verified both complete root-filter identities and the level-one comparisons.")


def check_rootless_expanding_orbits():
    # An integral filter of the marked vector is an arbitrary integral vector
    # in this cyclic basis. The Euclidean summand makes the minimum test finite.
    seed = (-1, 1, -2, 1)
    for n in (7, 8, 12):
        r = [[int(i == (j + 1) % n) for j in range(n)] for i in range(n)]
        s = [[r[i][j] + r[j][i] - int(i == j) for j in range(n)]
             for i in range(n)]
        square = matmul(s, s)
        gram = [[int(i == j) + square[i][j] for j in range(n)]
                for i in range(n)]
        assert gram[0][:3] == [4, -2, 1]
        assert matmul(matmul(transpose(r), gram), r) == gram
        for support_size in (1, 2):
            for support in combinations(range(n), support_size):
                for signs in cartesian_product((-1, 1), repeat=support_size):
                    norm = sum(signs[i] * signs[j] * gram[v][w]
                               for i, v in enumerate(support)
                               for j, w in enumerate(support))
                    assert norm >= 4

        c = [[0] * (n + 2) for _ in range(n + 2)]
        lorentz = [[0] * (n + 2) for _ in range(n + 2)]
        c[0][1] = c[1][0] = 1
        c[1][1] = 2
        c[1][2:] = matmul([gram[0]], r)[0]
        c[2][1] = 1
        lorentz[0][1] = lorentz[1][0] = -1
        for i in range(n):
            c[i + 2][2:] = r[i]
            lorentz[i + 2][2:] = gram[i]
        assert matmul(matmul(transpose(c), lorentz), c) == lorentz
        assert [matpow(c, j)[1][0] for j in (1, 2, 3)] == [1, 2, 3]
        p = add((0,) * (n - 1) + seed, tuple(reversed(seed)))
        assert characteristic(c) == p
        assert eval_poly(p, Q(7, 4)) < 0 < eval_poly(p, Q(2))
        if n == 12:
            check_pure_salem_reduction(p)
    print("Verified three expanding rootless cyclic orbits and their full Salem pencils.")


def check_pure_salem_reduction(p):
    """Frobenius irreducibility test in F_3[X] for the degree-14 member."""
    def reduced(a):
        a = [c % 3 for c in a]
        while a and a[-1] == 0:
            a.pop()
        return tuple(a)

    def remainder(a, b):
        a = list(reduced(a))
        while len(a) >= len(b):
            shift = len(a) - len(b)
            factor = a[-1] * pow(b[-1], -1, 3) % 3
            for j, coefficient in enumerate(b):
                a[j + shift] = (a[j + shift] - factor * coefficient) % 3
            while a and a[-1] == 0:
                a.pop()
        return tuple(a)

    p = reduced(p)
    assert len(p) == 15 and p[-1] == 1
    x = (0, 1)
    u = x
    for j in range(1, 15):
        u = remainder(product(u, u, u), p)
        if j in (2, 7):
            expected = (0,) * 9 + (1,) if j == 2 else (
                2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2)
            assert u == expected
            a, b = p, reduced(add(u, (0, -1)))
            while b:
                a, b = b, remainder(a, b)
            assert len(a) == 1
    assert u == x


def check_integer_charges():
    # The k=2 marked graph is the four-leaf star, rooted at its center.
    star = [[0] * 5 for _ in range(5)]
    for j in range(1, 5):
        star[0][j] = star[j][0] = 1
    assert characteristic(star) == (0, 0, 0, -4, 0, 1)
    for q in (1, 2, 3, 7):
        h = [row[:] for row in star]
        h[0][0] = q
        trace_factor = (-4, -q, 1)
        assert characteristic(h) == product((0, 0, 0, 1), trace_factor)
        assert signature([[h[i][j] + 2 * int(i == j) for j in range(5)]
                          for i in range(5)]) == (5, 0, 0)
        assert signature([[h[i][j] - 2 * int(i == j) for j in range(5)]
                          for i in range(5)]) == (1, 4, 0)

        # Actual divisible-orbit cusp: K=q I_2, R=diag(1,-1), t=(1,1).
        lorentz = [[0, -1, 0, 0], [-1, 0, 0, 0],
                   [0, 0, q, 0], [0, 0, 0, q]]
        c = [[0, 1, 0, 0], [1, q, q, -q],
             [0, 1, 1, 0], [0, 1, 0, -1]]
        assert matmul(matmul(transpose(c), lorentz), c) == lorentz
        assert [matpow(c, j)[1][0] for j in (1, 2)] == [1, q]
        expected = (1, -q, -2, -q, 1)
        assert characteristic(c) == expected
        assert transform_trace_polynomial(expected) == trace_factor

    numerator = add(
        product((-1, 0, 1), (1, 0, 0, 1)),
        (0, 2, 0, 0, -2),
    )
    assert numerator == product((-1, 1), (1, -1, -2, -1, 1))
    assert Q(25, 16) < 2
    print("Verified integer-charge transfers, divisible cusp spectra, and the Poisson factor.")


def check_exact_margins():
    sharp = tuple(x - 1 for x in bounds(Q(203, 100)))
    assert sharp == (
        Q(80721019, 349821681),
        Q(3096851846541413, 148442023379981487),
        Q(845473, 2275427),
    )
    norm_six = tuple(x - Q(101, 100) for x in bounds(Q(201, 100)))
    assert norm_six == (
        Q(3023243033, 10540026700),
        Q(1991008664963658199, 38685804073318170100),
        Q(92859299, 209060100),
    )
    assert all(x > 0 for x in sharp + norm_six)
    assert Q(20301, 10000) < Q(40, 17)
    assert Q(25, 16) ** 2 - Q(25, 16) - 1 < 0
    assert Q(59, 50) + Q(50, 59) < Q(203, 100)
    assert Q(10, 9) + Q(9, 10) > Q(201, 100)
    assert eval_poly(LEHMER, Q(59, 50)) == Q(9247445562263351, 97656250000000000)
    assert eval_poly(LEHMER, Q(10, 9)) == -Q(3492289709, 3486784401)
    # Exact numerator of 2 sinh(ell) - tanh(5 ell / 2), tau=exp(ell).
    numerator = add(
        product((-1, 0, 1), (1, 0, 0, 0, 0, 1)),
        (0, 1, 0, 0, 0, 0, -1),
    )
    assert numerator == product((-1, 1), (1, 0, -1, -1, -1, 0, 1))
    print("Verified all rational margins, Poisson polynomial, and Lehmer comparisons.")


def main():
    check_graph_operations()
    check_norm_six_pencil()
    check_exact_margins()
    check_path_sections()
    check_root_filter_identities()
    check_rootless_expanding_orbits()
    check_integer_charges()


if __name__ == "__main__":
    main()
