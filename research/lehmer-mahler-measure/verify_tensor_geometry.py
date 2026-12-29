#!/usr/bin/env python3
"""Exact controls for the tensor-section and hyperbolic-geometry audit.

Uses only the Python standard library. These finite checks validate the
stated identities; the uniform cusp bound is proved in the companion note.
Polynomial coefficients are in ascending order. Matrix entries are integers
except during the exact rational signature calculation.
"""

from fractions import Fraction
from itertools import combinations
from math import lcm


QUARTIC = (1, -1, -1, -1, 1)
LEHMER = (1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1)


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def matmul(a, b):
    columns = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in columns]
            for row in a]


def matpow(a, n):
    result = identity(len(a))
    while n:
        if n & 1:
            result = matmul(result, a)
        n >>= 1
        if n:
            a = matmul(a, a)
    return result


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def determinant(a):
    """Fraction-free Bareiss determinant, including zero-pivot handling."""
    n = len(a)
    if n == 0:
        return 1
    b = [list(row) for row in a]
    sign, previous = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if b[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            b[k], b[pivot] = b[pivot], b[k]
            sign = -sign
        value = b[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = value * b[i][j] - b[i][k] * b[k][j]
                assert numerator % previous == 0
                b[i][j] = numerator // previous
        for i in range(k + 1, n):
            b[i][k] = 0
        previous = value
    return sign * b[-1][-1]


def companion(p):
    assert len(p) >= 2 and p[-1] == 1
    d = len(p) - 1
    a = [[0] * d for _ in range(d)]
    for i in range(d - 1):
        a[i + 1][i] = 1
    for i in range(d):
        a[i][-1] = -p[i]
    return a


def power_sums(p, count):
    """Newton recurrence for sum(alpha**r), with s[0] = degree."""
    d = len(p) - 1
    assert p[-1] == 1
    s = [d]
    for r in range(1, count + 1):
        value = sum(p[d - j] * s[r - j]
                    for j in range(1, min(r, d + 1)))
        if r <= d:
            value += r * p[d - r]
        s.append(-value)
    return s


def trace_form(p):
    assert tuple(p) == tuple(reversed(p))
    s = power_sums(p, len(p) - 2)
    return [[s[abs(i - j)] for j in range(len(p) - 1)]
            for i in range(len(p) - 1)]


def signature(a):
    """Exact inertia by congruence and Schur complements, no eigenvalues."""
    b = [[Fraction(x) for x in row] for row in a]
    positive = negative = zero = 0
    while b:
        n = len(b)
        assert b == transpose(b)
        pivot = next((i for i in range(n) if b[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in range(n) for j in range(i + 1, n)
                         if b[i][j]), None)
            if pair is None:
                zero += n
                break
            i, j = pair
            # Replace basis vector e_i by e_i + e_j, a congruence.
            b[i] = [x + y for x, y in zip(b[i], b[j])]
            for row in b:
                row[i] += row[j]
            pivot = i
        if pivot != 0:
            b[0], b[pivot] = b[pivot], b[0]
            for row in b:
                row[0], row[pivot] = row[pivot], row[0]
        value = b[0][0]
        positive += value > 0
        negative += value < 0
        b = [[b[i][j] - b[i][0] * b[0][j] / value
              for j in range(1, n)] for i in range(1, n)]
    return positive, negative, zero


def exterior(a, k):
    indices = list(combinations(range(len(a)), k))
    return [[determinant([[a[i][j] for j in cols] for i in rows])
             for cols in indices] for rows in indices]


def elementary_from_powers(s, k):
    e = [1]
    for j in range(1, k + 1):
        numerator = sum((-1) ** (i - 1) * e[j - i] * s[i]
                        for i in range(1, j + 1))
        assert numerator % j == 0
        e.append(numerator // j)
    return e[k]


def substitute(p, step):
    q = [0] * ((len(p) - 1) * step + 1)
    for i, coefficient in enumerate(p):
        q[i * step] = coefficient
    return tuple(q)


def eval_poly(p, x):
    value = 0
    for coefficient in reversed(p):
        value = value * x + coefficient
    return value


def transform_trace_polynomial(p):
    """R with P(x) = x**d R(x + 1/x), for palindromic P of degree 2d."""
    assert tuple(p) == tuple(reversed(p)) and len(p) % 2 == 1
    d = (len(p) - 1) // 2
    cheb = [[2], [0, 1]]  # x**j + x**(-j) as a polynomial in t.
    for j in range(2, d + 1):
        q = [0] + cheb[-1]
        for i, value in enumerate(cheb[-2]):
            q[i] -= value
        cheb.append(q)
    result = [p[d]] + [0] * d
    for j in range(1, d + 1):
        for i, value in enumerate(cheb[j]):
            result[i] += p[d + j] * value
    return tuple(result)


def check_isometries():
    cases = [(QUARTIC, (3, 1, 0)), (LEHMER, (9, 1, 0)),
             ((1, 0, 0, 0, 1), (4, 0, 0)),
             ((1, 0, -3, 0, 1), (2, 2, 0))]
    cases += [(substitute(QUARTIC, step), (3 * step, step, 0))
              for step in (2, 3, 4, 6)]
    for p, expected in cases:
        c, h = companion(p), trace_form(p)
        assert determinant(c) == 1
        assert matmul(matmul(transpose(c), h), c) == h
        assert signature(h) == expected
        assert determinant(h) != 0
    assert signature([[0, 1], [1, 0]]) == (1, 1, 0)
    assert signature([[0, 0], [0, 0]]) == (0, 0, 2)
    print(f"Verified {len(cases)} integral isometries and exact signatures.")


def check_exterior_identities():
    for p in (QUARTIC, (1, 0, 0, 0, 1), (-1, -1, 0, 1)):
        c = companion(p)
        d = len(c)
        for n in (1, 2, 3):
            cn = matpow(c, n)
            powers = [d] + [trace(matpow(cn, j)) for j in range(1, d + 1)]
            alternating = 0
            for k in range(d + 1):
                left = matpow(exterior(c, k), n)
                right = exterior(cn, k)
                assert left == right
                assert trace(left) == elementary_from_powers(powers, k)
                alternating += (-1) ** k * trace(left)
            assert alternating == determinant(
                [[int(i == j) - cn[i][j] for j in range(d)] for i in range(d)])
    print("Verified exterior powers, Newton identities, and determinant sections.")


def check_delay_controls():
    step = lcm(1, 2, 3, 4)
    p = substitute(QUARTIC, step)
    c = companion(p)
    d = len(c)
    cn = identity(d)
    for n in range(1, 5):
        cn = matmul(cn, c)
        actual = determinant([[int(i == j) - cn[i][j] for j in range(d)]
                              for i in range(d)])
        assert actual == (-1) ** n
    # These are computed from power sums, independently of exterior matrix code.
    for step in (5, 12, 60):
        p = substitute(QUARTIC, step)
        s = power_sums(p, step - 1)
        assert all(value == 0 for value in s[1:])
        for k in range(1, min(8, step)):
            for n in range(1, min(8, step)):
                if k * n < step:
                    powers = [s[j * n] for j in range(k + 1)]
                    assert elementary_from_powers(powers, k) == 0
    # Nonnegative primitive controls: characteristic polynomial x**n - x - 1.
    for n in range(3, 9):
        a = [[0] * n for _ in range(n)]
        for i in range(n - 1):
            a[i][i + 1] = 1
        a[-1][0] = a[-1][1] = 1
        p = tuple([-1, -1] + [0] * (n - 2) + [1])
        assert a == transpose(companion(p))
        for x in (0, 1, 2, 3):
            assert determinant([[x * int(i == j) - a[i][j]
                                 for j in range(n)] for i in range(n)]) == eval_poly(p, x)
        assert all(trace(matpow(a, m)) == 0 for m in range(1, n - 1))
        assert trace(matpow(a, n - 1)) == n - 1
        assert trace(matpow(a, n)) == n
    print("Verified unit-resultant windows and delayed positive transfer controls.")


def check_trace_polynomials():
    assert transform_trace_polynomial(QUARTIC) == (-3, -1, 1)
    assert transform_trace_polynomial(LEHMER) == (3, 4, -5, -5, 1, 1)
    for p in (QUARTIC, LEHMER):
        r = transform_trace_polynomial(p)
        half_degree = (len(p) - 1) // 2
        for x in (Fraction(1, 2), Fraction(2), Fraction(3)):
            assert eval_poly(p, x) == x ** half_degree * eval_poly(r, x + 1 / x)
        assert eval_poly(r, 2) == eval_poly(p, 1) == -1
    print("Verified trace polynomials and the exact norm-at-two controls.")


def check_cusp_coxeter_control():
    """Lehmer's E10 element satisfies both unit cusp pairings exactly."""
    def polynomial_product(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return tuple(out)

    def characteristic(a):
        n = len(a)
        power, powers = identity(n), [n]
        for _ in range(n):
            power = matmul(power, a)
            powers.append(trace(power))
        return tuple((-1) ** k * elementary_from_powers(powers, k)
                     for k in range(n, -1, -1))

    def reflection(vector, gram):
        dual = matmul([vector], gram)[0]
        assert sum(x * y for x, y in zip(vector, dual)) == 2
        return [[int(i == j) - vector[i] * dual[j]
                 for j in range(len(vector))] for i in range(len(vector))]

    gram = [[2 * int(i == j) for j in range(8)] for i in range(8)]
    for i, j in ((0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7)):
        gram[i][j] = gram[j][i] = -1
    theta = [6, 3, 4, 2, 5, 4, 3, 2]
    assert determinant(gram) == 1 and signature(gram) == (8, 0, 0)
    assert matmul([theta], gram) == [[0, 0, 0, 0, 0, 0, 0, 1]]
    coxeter = identity(8)
    for root in identity(8):
        coxeter = matmul(coxeter, reflection(root, gram))
    rotation = matmul(reflection(theta, gram), coxeter)
    assert matmul(matmul(transpose(rotation), gram), rotation) == gram
    t = [-x for x in theta]
    dual_t = matmul([t], gram)[0]
    orbit, vector = [], t
    for _ in range(8):
        orbit.append(vector)
        vector = matmul(rotation, [[x] for x in vector])
        vector = [row[0] for row in vector]
    assert determinant(transpose(orbit)) == 1

    lorentz = [[0] * 10 for _ in range(10)]
    lorentz[0][1] = lorentz[1][0] = -1
    c = [[0] * 10 for _ in range(10)]
    c[0][1] = c[1][0] = c[1][1] = 1
    c[1][2:] = matmul([dual_t], rotation)[0]
    for i in range(8):
        lorentz[i + 2][2:] = gram[i]
        c[i + 2][1] = t[i]
        c[i + 2][2:] = rotation[i]
    assert matmul(matmul(transpose(c), lorentz), c) == lorentz
    assert c[1][0] == matpow(c, 2)[1][0] == 1
    assert characteristic(c) == LEHMER

    finite_word = identity(10)
    for i in range(8):
        finite_word[i + 2][2:] = coxeter[i]
    overextended = reflection([-1, 1] + [0] * 8, lorentz)
    affine = reflection([1, 0] + t, lorentz)
    assert matmul(matmul(overextended, affine), finite_word) == c

    phi3, phi5 = (1, 1, 1), (1, 1, 1, 1, 1)
    cyclotomic = polynomial_product(phi3, phi5)
    assert characteristic(rotation) == polynomial_product((-1, 0, 1), cyclotomic)
    inverse_rotation = matpow(rotation, 29)
    assert matmul(rotation, inverse_rotation) == identity(8)
    pencil = [[rotation[i][j] + inverse_rotation[i][j]
               + Fraction(t[i] * dual_t[j], 2)
               for j in range(8)] for i in range(8)]
    assert matmul(transpose(pencil), gram) == matmul(gram, pencil)
    expected_trace = polynomial_product(
        polynomial_product((1, 1), (-1, 1, 1)), transform_trace_polynomial(LEHMER))
    assert characteristic(pencil) == expected_trace
    assert transform_trace_polynomial(polynomial_product(LEHMER, cyclotomic)) == expected_trace
    print("Verified the E8 cusp pairings, E10 Coxeter word, and exact cyclotomic trace pencil.")


def main():
    check_isometries()
    check_exterior_identities()
    check_delay_controls()
    check_trace_polynomials()
    check_cusp_coxeter_control()


if __name__ == "__main__":
    main()
