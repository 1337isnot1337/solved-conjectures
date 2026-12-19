#!/usr/bin/env python3
"""Exact controls for unit-cusp-gap.md; Python standard library only.

The arithmetic theorems supply the uniform bounds. These controls
independently check the characteristic-polynomial transfer, including
negative cosets, repeated periods, cancellation, and actual hyperbolicity.
Polynomial coefficients ascend.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb

from verify_cyclotomic_root_sections import add, characteristic, product
from verify_exterior_lorentz import evaluate, sturm_chain, sturm_variations
from verify_tensor_geometry import (
    determinant, identity, matmul, matpow, signature, transform_trace_polynomial, transpose,
)


def scale(p, coefficient):
    return tuple(coefficient * x for x in p)


def shifted(p, exponent):
    return (0,) * exponent + tuple(p)


def binomial(period):
    return (1,) + (0,) * (period - 1) + (-1,)


def clearing_polynomial(q, cosets):
    """Cosets are (sign, residue, period); repeated cosets are permitted."""
    periods = sorted({d for _, _, d in cosets})
    assert periods
    denominator = product(*(binomial(d) for d in periods))
    polynomial = product((1, -q, -1), denominator)
    for sign, residue, period in cosets:
        assert sign in (-1, 1) and 0 <= residue < period
        first_positive = residue or period
        other = product(*(binomial(d) for d in periods if d != period))
        polynomial = add(polynomial, scale(shifted(other, first_positive + 1), -sign))
    terms = sum(x != 0 for x in polynomial)
    j, length = len(periods), len(cosets)
    assert len(polynomial) - 1 == sum(periods) + 2
    assert polynomial[0] == 1
    assert polynomial[-1] == (-1) ** (j + 1)
    assert terms <= 3 * 2 ** j + length * 2 ** (j - 1)
    return denominator, polynomial


def apply(a, v):
    return [sum(x * y for x, y in zip(row, v)) for row in a]


def dot(v, w):
    return sum(x * y for x, y in zip(v, w))


def make_cusp(r, t, positive_gram=None):
    """The exact integral block matrix on U perpendicular to a positive lattice."""
    n = len(t)
    positive_gram = identity(n) if positive_gram is None else positive_gram
    assert signature(positive_gram) == (n, 0, 0)
    dual_t = matmul([t], positive_gram)[0]
    norm = dot(dual_t, t)
    assert norm > 0 and norm % 2 == 0
    q = norm // 2
    c, gram = [[0] * (n + 2) for _ in range(n + 2)], [
        [0] * (n + 2) for _ in range(n + 2)
    ]
    c[0][1] = c[1][0] = 1
    c[1][1] = q
    c[1][2:] = matmul([dual_t], r)[0]
    gram[0][1] = gram[1][0] = -1
    for i in range(n):
        c[i + 2][1] = t[i]
        c[i + 2][2:] = r[i]
        gram[i + 2][2:] = positive_gram[i]
    assert matmul(matmul(transpose(c), gram), c) == gram
    assert signature(gram) == (n + 1, 1, 0)
    e = [1, 0] + [0] * n
    assert dot(e, apply(gram, apply(c, e))) == -1
    future = [1, 1] + [0] * n
    assert dot(future, apply(gram, future)) == -2
    assert dot(future, apply(gram, apply(c, future))) == -q - 2 < 0
    return c, q


def check_transfer(r, t, period, coset_decompositions):
    n = len(t)
    assert matmul(transpose(r), r) == identity(n)
    assert matpow(r, period) == identity(n)
    c, q = make_cusp(r, t)
    vectors, correlations = [], []
    vector = t[:]
    for _ in range(period):
        vectors.append(vector)
        correlations.append(dot(t, vector))
        vector = apply(r, vector)
    assert vector == t and correlations[0] == 2 * q

    # Exact positive semidefinite circulant Gram matrix, the Fourier-positivity
    # source. This is a full identity, not sampled Fourier eigenvalues.
    gram = [[dot(v, w) for w in vectors] for v in vectors]
    assert gram == [[correlations[(j - i) % period]
                     for j in range(period)] for i in range(period)]
    assert signature(gram)[1] == 0

    reverse_c = tuple(reversed(characteristic(c)))
    reverse_r = tuple(reversed(characteristic(r)))
    cleared = []
    for cosets in coset_decompositions:
        assert all(period % d == 0 for _, _, d in cosets)
        for j in range(2 * period):
            assert correlations[j % period] == sum(
                sign * int(j % d == residue) for sign, residue, d in cosets
            )
        denominator, polynomial = clearing_polynomial(q, cosets)
        # This is the exact identity that preserves Mahler measure.
        assert product(polynomial, reverse_r) == product(denominator, reverse_c)
        cleared.append(polynomial)

    inverse = transpose(r)
    h = [[r[i][j] + inverse[i][j] + Q(t[i] * t[j], 2)
          for j in range(n)] for i in range(n)]
    above_two = signature([[h[i][j] - 2 * int(i == j)
                            for j in range(n)] for i in range(n)])
    below_minus_two = signature([[h[i][j] + 2 * int(i == j)
                                  for j in range(n)] for i in range(n)])
    assert above_two[0] == 1
    assert below_minus_two[1] == 0
    return c, tuple(correlations), cleared, above_two


def check_nondivisible_orbit():
    n = 11
    r = [[0] * n for _ in range(n)]
    for i in range(n):
        r[(i + 1) % n][i] = 1
    t = [int(i in (0, 3)) - int(i in (1, 5)) for i in range(n)]
    correlations = (4, -1, -2, 1, 1, -1, -1, 1, 1, -2, -1)
    cosets = [(1 if value > 0 else -1, residue, n)
              for residue, value in enumerate(correlations)
              for _ in range(abs(value))]
    c, actual, polynomials, inertia = check_transfer(r, t, n, [cosets])
    assert actual == correlations and len(cosets) == 16
    assert actual[0] == 4 and actual[1] == -1
    assert inertia == (1, 9, 1)
    salem_factor = (1, -1, 0, 0, 0, -1, 0, 0, 0, -1, 1)
    assert characteristic(c) == product((-1, 1), (-1, 1), (1, 1), salem_factor)
    assert polynomials[0] == characteristic(c)

    v = [int(i in (0, 3, 4)) for i in range(n)]
    assert [x - y for x, y in zip(v, apply(r, v))] == t
    mean = Q(sum(v), n)
    assert sum((x - mean) ** 2 for x in v) == Q(24, 11) > 2
    print("Verified a hyperbolic norm-four orbit with odd correlations and exact sparse transfer.")


def check_mixed_periods():
    r = [[(1 if i < 3 else -1) * int(i == j) for j in range(4)]
         for i in range(4)]
    t = [1, 1, 1, 1]
    # 3 + (-1)^j = 2 + 2*1_even = 4 - 2*1_odd.
    positive = [(1, 0, 1)] * 2 + [(1, 0, 2)] * 2
    signed = [(1, 0, 1)] * 4 + [(-1, 1, 2)] * 2
    c, correlations, polynomials, inertia = check_transfer(r, t, 2, [positive, signed])
    assert correlations == (4, 2)
    assert polynomials[0] == polynomials[1]
    assert inertia == (1, 1, 2)
    outside_factor = (1, -2, -4, -2, 1)
    assert characteristic(c) == product((-1, 1), (-1, 1), outside_factor)
    assert polynomials[0] == product((1, -1), outside_factor)
    print("Verified mixed periods, signed cosets, repeated denominators, and exact cancellation.")


def check_cc_realization(p, numerator, period, expected):
    """Recover and check the actual integral lattice from a CC quotient."""
    d = len(p) - 1
    reverse_p, reverse_q = tuple(reversed(p)), tuple(reversed(numerator))
    series = []
    for j in range(2 * period + 1):
        value = reverse_q[j] if j < len(reverse_q) else 0
        value -= sum(reverse_p[k] * series[j - k]
                     for k in range(1, min(j, d) + 1))
        series.append(value)
    q = series[0]
    assert q > 0 and series[period] == series[2 * period] == 2 * q
    correlations = [2 * q] + series[1:period]
    assert series[1:period + 1] == series[period + 1:2 * period + 1]
    assert all(correlations[j] == correlations[-j % period] for j in range(period))

    gram = [[correlations[(j - i) % period] for j in range(d)] for i in range(d)]
    assert signature(gram) == (d, 0, 0)
    r = [[0] * d for _ in range(d)]
    for i in range(d - 1):
        r[i + 1][i] = 1
    for i in range(d):
        r[i][-1] = -p[i]
    assert matpow(r, period) == identity(d)
    assert characteristic(r) == p
    assert matmul(matmul(transpose(r), gram), r) == gram
    t = [1] + [0] * (d - 1)

    # The first d cyclic vectors form an integral basis because P is monic.
    # Check that the resulting quotient Gram form realizes the entire period.
    vectors, vector = [], t[:]
    for _ in range(period):
        vectors.append(vector)
        vector = apply(r, vector)
    full = [[dot(v, apply(gram, w)) for w in vectors] for v in vectors]
    assert full == [[correlations[(j - i) % period]
                     for j in range(period)] for i in range(period)]
    assert signature(full) == (d, 0, period - d)

    c, actual_q = make_cusp(r, t, gram)
    assert actual_q == q
    assert characteristic(c) == expected
    assert expected == add(product((-1, 0, 1), p), scale(shifted(numerator, 1), -1))
    assert dot(t, apply(gram, t)) == 2 * q


def check_inverse_cc_realization():
    # McKee-Smyth (2012), Section 3.1: P is monic, Q has leading
    # coefficient two. Recover the lattice from Q/P, not from a supplied C.
    p = product((-1,) + (0,) * 6 + (1,), (1, 0, 0, 1))
    numerator = (2, 0, 1, 2, 1, 2, 1, 2, 1, 0, 2)
    salem = (1, -2, -1, 0, -3, 0, -1, -2, 1)
    check_cc_realization(p, numerator, 42, product((1, 0, 0, 0, 1), salem))
    print("Verified the inverse CC construction: integral rank-ten orbit and exact Salem spectrum.")


def check_interlacing_normalizations():
    # One target exercises even/odd deg(KT), a nonconstant cyclotomic K,
    # and a genuine product quotient with a nonzero Schur complement.
    salem = (1, -1, -1, -1, 1)
    minus, plus = (-1, 1), (1, 1)
    even_l = product(plus, (1, 0, 1))
    even_n = (-3, 0, 0, 3)
    odd_l = (1, 1, 1, 1, 1)
    odd_n = scale(product((-1, 0, 1), (1, 1, 1)), 2)
    for s, l, n, period in (
        (salem, even_l, even_n, 4),
        (product(plus, salem), odd_l, odd_n, 5),
    ):
        assert l == tuple(reversed(l)) and l[-1] == 1
        assert sum(l) >= -sum(s) > 0
        # No rational-function simplification is presumed by this check.
        assert shifted(n, 1) == product(minus, add(product(plus, l), scale(s, -1)))
        check_cc_realization(l, n, period, product(minus, s))

    # The target trace is the larger zero of y^2-y-3. Its root lies
    # between 2 and 7/3, and 7/3 < sqrt(6), so the small-product branch applies.
    trace = (-3, -1, 1)
    assert evaluate(trace, Q(2)) < 0 < evaluate(trace, Q(7, 3))
    assert Q(7, 3) ** 2 < 6
    p1, q1 = even_l, product(minus, (2, 3, 2))
    p2, q2 = (1, 1, 1), (-1, 0, 1)
    product_equation = add(shifted(product(q1, q2), 1),
                           scale(product(minus, minus, p1, p2), -1))
    assert product_equation == scale(product(minus, minus, plus, salem), -1)
    # The Schur quotient is (z-1)/(z+1), and the sum is even_n/even_l.
    schur_numerator_times_z = product(minus, add(product(plus, q2),
                                                scale(product(minus, p2), -1)))
    assert schur_numerator_times_z == shifted(product(minus, minus), 1)
    assert add(q1, product(minus, (1, 0, 1))) == even_n
    print("Verified A2 normalization in both parities and a small product Schur normalization.")


def reciprocal_trace_image(p):
    """For degree n, return z^n p(z+z^-1) exactly."""
    n = len(p) - 1
    result = [0] * (2 * n + 1)
    for j, coefficient in enumerate(p):
        for h in range(j + 1):
            result[n + j - 2 * h] += coefficient * comb(j, h)
    return tuple(result)


def make_matrix_cusp(r, t, coupling=None):
    n, k = len(r), len(t[0])
    dual_t = transpose(t)
    frame_gram = matmul(dual_t, t)
    q = [[Q(x, 2) for x in row] for row in frame_gram] if coupling is None \
        else [[Q(x) for x in row] for row in coupling]
    assert all(x.denominator == 1 for row in q for x in row)
    assert [[q[i][j] + q[j][i] for j in range(k)] for i in range(k)] == frame_gram
    size = n + 2 * k
    c, gram = [[0] * size for _ in range(size)], [[0] * size for _ in range(size)]
    top_right = matmul(dual_t, r)
    for i in range(k):
        c[i][k + i] = c[k + i][i] = 1
        gram[i][k + i] = gram[k + i][i] = -1
        for j in range(k):
            c[k + i][k + j] = q[i][j]
        c[k + i][2 * k:] = top_right[i]
    for i in range(n):
        c[2 * k + i][k:2 * k] = t[i]
        c[2 * k + i][2 * k:] = r[i]
        gram[2 * k + i][2 * k + i] = 1
    assert signature(gram) == (n + k, k, 0)
    assert matmul(matmul(transpose(c), gram), c) == gram
    return c, q


def cleared_channel_determinant(q, moments):
    """Exact clearing of a matrix period, or of the empty zero sequence."""
    period, k = len(moments), len(q)
    denominator = binomial(period) if period else (1,)
    b = [[None] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            diagonal = int(i == j)
            entry = product((diagonal, -q[i][j], -diagonal), denominator)
            for a in range(1, period + 1):
                entry = add(entry, shifted((-moments[a % period][i][j],), a + 1))
            b[i][j] = entry
    determinant_b = (0,)
    for permutation in permutations(range(k)):
        inversions = sum(permutation[i] > permutation[j]
                         for i in range(k) for j in range(i + 1, k))
        term = product(*(b[i][permutation[i]] for i in range(k)))
        determinant_b = add(determinant_b, scale(term, (-1) ** inversions))
    assert determinant_b[0] == 1
    assert determinant_b[-1] == (1 if period else (-1) ** k)
    assert len(determinant_b) - 1 == k * (period + 2)
    return denominator, determinant_b


def check_coupled_matrix_channels():
    n, k, period = 8, 2, 8
    r, reversal = [[0] * n for _ in range(n)], [[0] * n for _ in range(n)]
    for i in range(n):
        r[(i + 1) % n][i] = 1
        reversal[(1 - i) % n][i] = 1
    t = [[0] * k for _ in range(n)]
    t[0][0], t[1][0], t[7][1], t[2][1] = 1, -1, 1, -1
    dual_t = transpose(t)
    q = [[Q(x, 2) for x in row] for row in matmul(dual_t, t)]
    assert q == identity(k)
    assert matmul(matmul(reversal, r), reversal) == transpose(r)
    assert matmul(reversal, t) == [[-x for x in row] for row in t]
    moments = [matmul(matmul(dual_t, matpow(r, j)), t) for j in range(period)]
    assert all(a == transpose(a) for a in moments)
    assert moments[1] == [[-1, 1], [1, 0]]
    assert moments[2] == [[0, -1], [-1, 0]]
    assert matmul(moments[1], moments[2]) != matmul(moments[2], moments[1])

    c, actual_q = make_matrix_cusp(r, t)
    assert actual_q == q

    update = matmul(t, dual_t)
    h = [[r[i][j] + r[j][i] + Q(update[i][j], 2)
          for j in range(n)] for i in range(n)]
    assert signature([[h[i][j] - 2 * int(i == j)
                       for j in range(n)] for i in range(n)]) == (1, 6, 1)
    assert signature([[h[i][j] - Q(5, 2) * int(i == j)
                       for j in range(n)] for i in range(n)]) == (0, 8, 0)
    assert signature([[h[i][j] + 2 * int(i == j)
                       for j in range(n)] for i in range(n)]) == (8, 0, 0)
    salem = (1, 0, 0, -1, -1, -1, 0, 0, 1)
    chi_c = product((-1, 1), (-1, 1), (-1, 1), (1, 1), salem)
    chi_h = product((0, 1), (-2, 1), (-2, 0, 1), (1, -1, -4, 0, 1))
    assert characteristic(c) == chi_c
    assert characteristic(h) == chi_h
    assert product(reciprocal_trace_image(chi_h), (-1, 0, 1), (-1, 0, 1)) \
        == product(chi_c, characteristic(r))

    # Singleton cosets of the common period give a common D=1-x^8.
    # Check the full determinant transfer, including all cyclotomic extras.
    denominator, determinant_b = cleared_channel_determinant(q, moments)
    assert product(determinant_b, tuple(reversed(characteristic(r)))) \
        == product(denominator, denominator, tuple(reversed(chi_c)))
    assert determinant_b == product(denominator, tuple(reversed(chi_c)))
    print("Verified coupled reversible matrix channels, exact Mahler transfer, and 1<M<2.")


def check_two_expanding_pairs():
    n, k = 26, 2
    r, reversal = [[0] * n for _ in range(n)], [[0] * n for _ in range(n)]
    for i in range(n):
        r[(i + 1) % n][i] = 1
        reversal[(1 - i) % n][i] = 1
    t = [[0] * k for _ in range(n)]
    t[21][0], t[6][0], t[24][1], t[3][1] = 1, -1, 1, -1
    assert matmul(reversal, t) == [[-x for x in row] for row in t]
    assert matmul(matmul(reversal, r), reversal) == transpose(r)
    dual_t = transpose(t)
    moments, orbit = [], t
    for _ in range(n):
        moments.append(matmul(dual_t, orbit))
        orbit = matmul(r, orbit)
    assert orbit == t and all(a == transpose(a) for a in moments)
    c, q = make_matrix_cusp(r, t)
    assert q == identity(k)
    update = matmul(t, dual_t)
    h = [[r[i][j] + r[j][i] + Q(update[i][j], 2)
          for j in range(n)] for i in range(n)]

    def inertia_at(value):
        return signature([[h[i][j] - value * int(i == j)
                           for j in range(n)] for i in range(n)])

    a, b = Q(231, 200), Q(173, 100)
    assert inertia_at(2) == (2, 23, 1)
    assert inertia_at(a + 1 / a) == (1, 25, 0)
    assert inertia_at(b + 1 / b) == (0, 26, 0)
    assert a * b == Q(39963, 20000) < 2
    denominator, determinant_b = cleared_channel_determinant(q, moments)
    reverse_c = tuple(reversed(characteristic(c)))
    # Since R is a single cycle, reverse chi_R equals D.
    assert determinant_b == product(denominator, reverse_c)
    print("Verified two expanding pairs with full Mahler measure below 39963/20000<2.")
    return r, reverse_c


def check_nonsymmetric_two_channels(r, expected_reverse_c):
    n, k = len(r), 2
    assert n == 26
    t = [[0] * k for _ in range(n)]
    t[21][0], t[6][0], t[25][1], t[4][1] = 1, -1, 1, -1
    dual_t = transpose(t)
    moments, orbit = [], t
    for _ in range(n):
        moments.append(matmul(dual_t, orbit))
        orbit = matmul(r, orbit)
    assert orbit == t
    assert moments[2] == [[0, 1], [0, 0]]
    assert moments[2] != transpose(moments[2])
    c, q = make_matrix_cusp(r, t)
    assert q == identity(k)
    reverse_c = tuple(reversed(characteristic(c)))
    # This exact isospectral identity transfers both certified expanding
    # pairs and the strict product bound from the symmetric control above.
    assert reverse_c == expected_reverse_c
    denominator, determinant_b = cleared_channel_determinant(q, moments)
    assert determinant_b == product(denominator, reverse_c)

    # A vanishing T does not prohibit expansion when Q has a skew part.
    # The inactive positive direction only adds the cyclotomic factor z-1.
    skew = [[0, 3], [-3, 0]]
    zero_c, actual_skew = make_matrix_cusp([[1]], [[0, 0]], skew)
    assert actual_skew == skew
    outside = (1, 0, 7, 0, 1)
    assert characteristic(zero_c) == product((-1, 1), outside)
    empty_denominator, empty_determinant = cleared_channel_determinant(skew, [])
    assert empty_denominator == (1,)
    assert empty_determinant == outside
    assert product(empty_determinant, (1, -1)) \
        == tuple(reversed(characteristic(zero_c)))
    print("Verified nonsymmetric two-channel transfer, isospectral small measure, and zero-T skew coupling.")


def inverse(a):
    n = len(a)
    b = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if b[i][j])
        b[j], b[pivot] = b[pivot], b[j]
        value = b[j][j]
        b[j] = [x / value for x in b[j]]
        for i in range(n):
            if i != j:
                value = b[i][j]
                b[i] = [x - value * y for x, y in zip(b[i], b[j])]
    result = [row[n:] for row in b]
    assert matmul(a, result) == identity(n)
    return result


def rank(a):
    b, pivot_row = [[Q(x) for x in row] for row in a], 0
    for j in range(len(b[0])):
        pivot = next((i for i in range(pivot_row, len(b)) if b[i][j]), None)
        if pivot is None:
            continue
        b[pivot_row], b[pivot] = b[pivot], b[pivot_row]
        for i in range(pivot_row + 1, len(b)):
            value = b[i][j] / b[pivot_row][j]
            b[i] = [x - value * y for x, y in zip(b[i], b[pivot_row])]
        pivot_row += 1
        if pivot_row == len(b):
            break
    return pivot_row


def realification(real, imaginary):
    return ([list(u) + [-x for x in v] for u, v in zip(real, imaginary)]
            + [list(v) + list(u) for u, v in zip(real, imaginary)])


def cayley_at_i(c):
    """Real and imaginary parts of (C+iI)(I+iC)^-1, exactly rational."""
    size = len(c)
    square = matmul(c, c)
    denominator = inverse([[int(i == j) + square[i][j]
                            for j in range(size)] for i in range(size)])
    real = matmul([[2 * x for x in row] for row in c], denominator)
    imaginary = matmul([[int(i == j) - square[i][j]
                        for j in range(size)] for i in range(size)], denominator)
    # (U+iV)(I+iC)=C+iI checks the full complex Cayley identity.
    vc, uc = matmul(imaginary, c), matmul(real, c)
    assert [[real[i][j] - vc[i][j] for j in range(size)] for i in range(size)] == c
    assert [[imaginary[i][j] + uc[i][j] for j in range(size)]
            for i in range(size)] == identity(size)
    return real, imaginary


def cayley_trace_polynomial(p):
    """Cayley numerator from y=z+z^-1=4x/(1+x^2)."""
    trace_polynomial = transform_trace_polynomial(p)
    d, result = len(trace_polynomial) - 1, (0,)
    for j, coefficient in enumerate(trace_polynomial):
        term = product(*([(1, 0, 1)] * (d - j)))
        result = add(result, scale(shifted(term, j), coefficient * 4 ** j))
    assert len(result) - 1 == 2 * d
    return result


def check_general_three_channels():
    n, k = 6, 3
    r = [[0] * n for _ in range(n)]
    for j in range(n):
        r[(j + 1) % n][j] = 1
    t = [[0] * k for _ in range(n)]
    for j in range(k):
        t[2 * j][j], t[2 * j + 1][j] = 1, -1
    coupling = [[1, 1, -1], [-1, 1, 1], [1, -1, 1]]
    c, q = make_matrix_cusp(r, t, coupling)
    moments = [matmul(matmul(transpose(t), matpow(r, j)), t) for j in range(n)]
    assert q != transpose(q)
    assert moments[1] == [[-1, 0, -1], [-1, -1, 0], [0, -1, -1]]
    assert moments[1] != transpose(moments[1])

    octic = (1, -2, 4, 4, -5, 4, 4, -2, 1)
    chi_c = product((-1, 1), (-1, 1), (1, 1, 1), octic)
    assert characteristic(c) == chi_c
    denominator, determinant_b = cleared_channel_determinant(q, moments)
    assert determinant_b == product(denominator, denominator, tuple(reversed(chi_c)))

    size = len(c)
    c0, gram = [[0] * size for _ in range(size)], [[0] * size for _ in range(size)]
    for j in range(k):
        c0[j][k + j] = c0[k + j][j] = 1
        gram[j][k + j] = gram[k + j][j] = -1
    for j in range(n):
        c0[2 * k + j][2 * k:] = r[j]
        gram[2 * k + j][2 * k + j] = 1
    assert matmul(transpose(c0), c0) == identity(size)
    assert matmul(matmul(transpose(c0), gram), c0) == gram
    difference = [[c[i][j] - c0[i][j] for j in range(size)] for i in range(size)]
    assert rank(difference) == 2 * k

    u, v = cayley_at_i(c)
    u0, v0 = cayley_at_i(c0)
    ju, jv = matmul(gram, u), matmul(gram, v)
    ju0, jv0 = matmul(gram, u0), matmul(gram, v0)
    assert ju == transpose(ju) and ju0 == transpose(ju0)
    assert jv == [[-x for x in row] for row in transpose(jv)]
    assert jv0 == [[-x for x in row] for row in transpose(jv0)]
    delta_u = [[u[i][j] - u0[i][j] for j in range(size)] for i in range(size)]
    delta_v = [[v[i][j] - v0[i][j] for j in range(size)] for i in range(size)]
    assert rank(realification(delta_u, delta_v)) == 4 * k

    phi3_cayley, phi6_cayley = (1, 4, 1), (1, -4, 1)
    octic_cayley = cayley_trace_polynomial(octic)
    assert cayley_trace_polynomial(chi_c) \
        == scale(product((-1, 1), (-1, 1), phi3_cayley, octic_cayley), -2)
    chains = [sturm_chain(p) for p in (phi3_cayley, phi6_cayley, octic_cayley)]
    assert all(len(chain[-1]) == 1 for chain in chains)

    def less(chain, x):
        return sturm_variations(chain, "-infinity") - sturm_variations(chain, x)

    # Four nonreal Cayley roots account for two expanding/contracting pairs.
    assert less(chains[2], "+infinity") == 4
    for x in (Q(-10), Q(-3), Q(-1, 2), Q(0), Q(1, 2), Q(2), Q(10)):
        assert all(evaluate(chain[0], x) for chain in chains)
        count = 2 * int(x > 1) + less(chains[0], x) + less(chains[2], x)
        count0 = (4 * int(x > 1) + 4 * int(x > -1)
                  + less(chains[0], x) + less(chains[1], x))
        h = [[ju[i][j] - x * gram[i][j] for j in range(size)] for i in range(size)]
        h0 = [[ju0[i][j] - x * gram[i][j] for j in range(size)] for i in range(size)]
        inertia = signature(realification(h, jv))
        inertia0 = signature(realification(h0, jv0))
        assert inertia[2] == inertia0[2] == 0
        assert inertia[1] % 2 == inertia0[1] % 2 == 0
        negative, negative0 = inertia[1] // 2, inertia0[1] // 2
        assert count - negative == (2 * int(x > 1) - k)
        assert count0 - negative0 == (2 * k * int(x > 1) - k)
        assert abs(negative - negative0) <= 2 * k
        assert abs(count - count0) <= 4 * k
    print("Verified nonsymmetric rank-three transfer, complex Cayley rank, and exact Sturm/inertia counts.")


def permutation_matrix(size, cycles):
    result = identity(size)
    for cycle in cycles:
        for source, target in zip(cycle, cycle[1:] + cycle[:1]):
            for row in result:
                row[source] = 0
            result[target][source] = 1
    return result


def coordinate_vector(size, entries):
    return [entries.get(i, 0) for i in range(size)]


def root_dilation_control(r, reversal, roots, pairs, singletons, minus, period):
    """Use unnormalized norm-two basis vectors; all calculations stay rational."""
    n, k = len(r), len(roots)
    t = transpose(roots)
    assert matpow(r, period) == identity(n)
    assert matmul(reversal, reversal) == identity(n)
    assert matmul(matmul(reversal, r), reversal) == transpose(r)
    assert matmul(reversal, t) == t
    moments = [matmul(matmul(transpose(t), matpow(r, j)), t) for j in range(period)]
    assert all(a == transpose(a) for a in moments)
    assert all(dot(v, v) == 2 for v in roots + pairs)
    singleton_vectors = [identity(n)[j] for j in singletons]
    plus = pairs + singleton_vectors
    basis = plus + minus
    assert len(basis) == n
    assert all(dot(v, w) == 0 for i, v in enumerate(basis) for w in basis[i + 1:])
    assert all(apply(reversal, v) == v for v in plus)
    assert all(apply(reversal, v) == [-x for x in v] for v in minus)
    involution = matmul(r, reversal)
    assert involution == transpose(involution)
    assert matmul(involution, involution) == identity(n)
    charges = [sum(root == v or root == [-x for x in v] for root in roots) for v in pairs]
    assert sum(charges) == k
    p, s = len(pairs), len(singletons)
    a = [[dot(v, apply(involution, w)) + charges[i] * int(i == j)
          for j, w in enumerate(pairs)] for i, v in enumerate(pairs)]
    b = [[dot(v, apply(involution, w)) for w in singleton_vectors] for v in pairs]
    d = [[dot(v, apply(involution, w)) for w in singleton_vectors] for v in singleton_vectors]
    assert any(value for row in b for value in row)  # The twin coupling is genuinely used.
    twin = [a[i] + b[i] + b[i] for i in range(p)]
    lower = [list(row) + d[i] + d[i] for i, row in enumerate(transpose(b))]
    twin += lower + [row[:] for row in lower]
    assert twin == transpose(twin)
    assert all(isinstance(x, int) for row in twin for x in row)

    update = matmul(t, transpose(t))
    h = [[r[i][j] + r[j][i] + Q(update[i][j], 2)
          for j in range(n)] for i in range(n)]
    plus_matrix = [[dot(v, apply(h, w)) / Q(dot(v, v)) for w in plus] for v in plus]
    expected_plus = [a[i] + b[i] for i in range(p)]
    expected_plus += [[2 * x for x in row] + [2 * x for x in d[i]]
                      for i, row in enumerate(transpose(b))]
    assert plus_matrix == expected_plus
    minus_matrix = [[dot(v, apply(h, w)) / Q(dot(v, v)) for w in minus] for v in minus]
    chi_h, chi_twin, chi_minus = characteristic(h), characteristic(twin), characteristic(minus_matrix)
    assert product(chi_twin, chi_minus) == shifted(chi_h, s)
    assert product(characteristic(plus_matrix), chi_minus) == chi_h

    c, _ = make_matrix_cusp(r, t)
    chi_c, chi_r = characteristic(c), characteristic(r)
    assert product(reciprocal_trace_image(chi_h), *([(-1, 0, 1)] * k)) \
        == product(chi_c, chi_r)
    denominator, determinant_b = cleared_channel_determinant(
        [[Q(x, 2) for x in row] for row in moments[0]], moments)
    assert product(determinant_b, tuple(reversed(chi_r))) \
        == product(*([denominator] * k), tuple(reversed(chi_c)))
    return chi_minus, charges


def check_root_lattice_dilations():
    n = 7
    r = permutation_matrix(n, [(0, 1, 2), (3, 4), (5, 6)])
    reversal = permutation_matrix(n, [(1, 2)])
    vector = lambda entries: coordinate_vector(n, entries)
    t1, t2 = vector({0: 1, 3: -1}), vector({4: 1, 5: -1})
    pairs = [vector({1: 1, 2: 1}), vector({0: 1, 3: -1}),
             vector({0: 1, 3: 1}), vector({4: 1, 5: -1}), vector({4: 1, 5: 1})]
    chi_minus, charges = root_dilation_control(
        r, reversal, [t1, t2, t1], pairs, [6], [vector({1: 1, 2: -1})], 6)
    assert chi_minus == (1, 1) and max(charges) == 2
    orbit_roots = [apply(matpow(r, j), t) for j in range(6) for t in (t1, t2)]
    edges = [tuple(i for i, x in enumerate(v) if x) for v in orbit_roots]
    reached = {0}
    for _ in range(n):
        reached |= {v for a, b in edges for u, v in ((a, b), (b, a)) if u in reached}
    assert len(reached) == n  # Connected root edges generate the full A6 lattice.

    n = 5
    r = permutation_matrix(n, [(0, 2), (1, 4)])
    vector = lambda entries: coordinate_vector(n, entries)
    roots = [vector({0: 1, 1: -1}), vector({0: 1, 1: 1}), vector({2: 1, 3: -1})]
    pairs = roots[:2] + [roots[2], vector({2: 1, 3: 1})]
    chi_minus, charges = root_dilation_control(r, identity(n), roots, pairs, [4], [], 2)
    assert chi_minus == (1,) and charges == [1, 1, 1, 0]
    orbit_roots = roots + [apply(r, t) for t in roots]
    assert all(sum(v) % 2 == 0 for v in orbit_roots)
    assert any(abs(determinant(list(basis))) == 2 for basis in combinations(orbit_roots, n))
    print("Verified exact A6 and D5 twin dilations, parallel charges, shared root pairs, and cyclotomic extras.")


def check_even_divisible_channels():
    # Doubling each coordinate realizes twice the A2 Gram form inside Z^6.
    r0 = permutation_matrix(3, [(0, 2)])
    u = [[1, 0], [-1, 1], [0, -1]]
    r = [row + [0] * 3 for row in r0] + [[0] * 3 + row for row in r0]
    t = u + [row[:] for row in u]
    c, q = make_matrix_cusp(r, t)
    assert q == [[2, -1], [-1, 2]]
    moments = [matmul(matmul(transpose(t), matpow(r, j)), t) for j in range(2)]
    assert all(a == transpose(a) and all(x % 2 == 0 for row in a for x in row) for a in moments)
    assert moments[0][0][1] == -2  # Scaled norm-two roots are not orthogonal.
    update0, update = matmul(u, transpose(u)), matmul(t, transpose(t))
    small = [[2 * r0[i][j] + update0[i][j] for j in range(3)] for i in range(3)]
    h = [[2 * r[i][j] + Q(update[i][j], 2) for j in range(6)] for i in range(6)]
    inactive = [[2 * x for x in row] for row in r0]
    assert characteristic(h) == product(characteristic(small), characteristic(inactive))
    assert product(reciprocal_trace_image(characteristic(h)), (-1, 0, 1), (-1, 0, 1)) \
        == product(characteristic(c), characteristic(r))
    assert signature([[small[i][j] - 2 * int(i == j) for j in range(3)] for i in range(3)])[0] > 0
    print("Verified the even-divisibility integer-symmetric transfer with nonorthogonal norm-four columns.")


def check_bounded_channel_witness():
    # Mixed norms 4, 2, 8; the last port is parabolic and makes B singular.
    # Neither of the first two ports expands alone, but their pair does.
    n, k, period = 12, 3, 8
    r = permutation_matrix(n, [tuple(range(8))])
    for i in range(8, n):
        r[i][i] = -1
    t = [[0] * k for _ in range(n)]
    t[0][0], t[1][0], t[8][0], t[9][0] = 1, -1, 1, 1
    t[7][1], t[2][1] = 1, -1
    t[10][2], t[11][2] = 2, 2
    c, q = make_matrix_cusp(r, t)
    assert q == [[2, 0, 0], [0, 1, 0], [0, 0, 4]]
    orbits = [matmul(matpow(r, a), t) for a in range(period)]
    assert matpow(r, period) == identity(n)
    assert all(sum(orbits[a][i][j] for a in range(period)) == 0
               for i in range(n) for j in range(k))
    moments = [matmul(transpose(t), orbit) for orbit in orbits]
    assert all(a == transpose(a) for a in moments)
    assert moments[1][0][0] == -3  # Odd norm-four correlation.

    # The finite group-inverse formula on Fix(R)^perp.
    w = [[-sum(Q(a, period) * orbits[a][i][j] for a in range(period))
          for j in range(k)] for i in range(n)]
    rw = matmul(r, w)
    assert [[w[i][j] - rw[i][j] for j in range(k)] for i in range(n)] == t
    w_orbits = [matmul(matpow(r, a), w) for a in range(period)]
    assert all(sum(w_orbits[a][i][j] for a in range(period)) == 0
               for i in range(n) for j in range(k))
    m = [matmul(transpose(w), orbit) for orbit in w_orbits]
    assert all(a == transpose(a) for a in m)
    assert m[0] == [[Q(11, 8), Q(5, 8), 0],
                    [Q(5, 8), Q(15, 8), 0], [0, 0, 2]]
    b = [[2 * int(i == j) - m[0][i][j] for j in range(k)] for i in range(k)]
    assert signature(b) == (1, 1, 1)
    d = [[[m[0][i][j] - m[a][i][j] for j in range(k)] for i in range(k)]
         for a in range(period)]
    assert d[0] == [[0] * k for _ in range(k)] and d[1] == q
    assert all(x.denominator == 1 for a in d for row in a for x in row)
    for a in range(period):
        assert [[d[(a + 1) % period][i][j] - 2 * d[a][i][j]
                 + d[(a - 1) % period][i][j] for j in range(k)] for i in range(k)] \
            == moments[a]

    labels = [(i, a) for i in range(k) for a in range(period)]
    gram = [[2 * int(i == j) - d[(bb - aa) % period][i][j]
             for j, bb in labels] for i, aa in labels]
    direct = [[sum(w_orbits[aa][v][i] * w_orbits[bb][v][j] for v in range(n))
               + b[i][j] for j, bb in labels] for i, aa in labels]
    assert gram == direct and gram == transpose(gram)
    assert all(gram[i][i] == 2 for i in range(len(gram)))
    assert signature(gram) == (10, 1, 13)
    average = [[Q(int(i == j), period) for j in range(k)] for i, _ in labels]
    assert matmul(matmul(transpose(average), gram), average) == b
    negative = apply(average, [1, 1, 0])
    assert dot(negative, apply(gram, negative)) == Q(-1, 2)

    principal = lambda a, indices: [[a[i][j] for j in indices] for i in indices]
    trace_base = [[r[i][j] + r[j][i] for j in range(n)] for i in range(n)]
    # Every label subset satisfies the exact positivity equivalence.
    for size in range(1, k + 1):
        for ports in combinations(range(k), size):
            sub_t = [[row[j] for j in ports] for row in t]
            update = matmul(sub_t, transpose(sub_t))
            trace = [[trace_base[i][j] + Q(update[i][j], 2) for j in range(n)]
                     for i in range(n)]
            trace_signature = signature([[trace[i][j] - 2 * int(i == j)
                                          for j in range(n)] for i in range(n)])
            negative_count = signature(principal(b, ports))[1]
            orbit_indices = [v for v, (i, _) in enumerate(labels) if i in ports]
            assert trace_signature[0] == negative_count \
                == signature(principal(gram, orbit_indices))[1]
            assert (negative_count > 0) == ({0, 1} <= set(ports))

    # Delete redundant roots from this one designed control, retaining a
    # negative Gram direction. This is not an enumeration of signed graphs.
    core = list(range(len(gram)))
    for index in core[:]:
        smaller = [v for v in core if v != index]
        if signature(principal(gram, smaller))[1]:
            core = smaller
    assert len(core) <= 10 and signature(principal(gram, core))[1] == 1
    assert all(signature(principal(gram, [v for v in core if v != index]))[1] == 0
               for index in core)
    ports = sorted({labels[index][0] for index in core})
    assert ports == [0, 1]
    sub_t = [[row[j] for j in ports] for row in t]
    sub_c, sub_q = make_matrix_cusp(r, sub_t)
    sub_update = matmul(sub_t, transpose(sub_t))
    sub_h = [[trace_base[i][j] + Q(sub_update[i][j], 2) for j in range(n)]
             for i in range(n)]
    assert signature([[sub_h[i][j] - 2 * int(i == j) for j in range(n)]
                      for i in range(n)]) == (1, 10, 1)
    assert signature([[sub_h[i][j] + 2 * int(i == j) for j in range(n)]
                      for i in range(n)])[1] == 0
    chi_sub, chi_r = characteristic(sub_c), characteristic(r)
    assert product(reciprocal_trace_image(characteristic(sub_h)), (-1, 0, 1), (-1, 0, 1)) \
        == product(chi_sub, chi_r)
    # Adding the null-B port changes only the indicated cyclotomic factors.
    assert product(characteristic(c), (1, 1)) \
        == product(chi_sub, (-1, 1), (-1, 1), (-1, 1))
    sub_moments = [principal(a, ports) for a in moments]
    denominator, cleared = cleared_channel_determinant(sub_q, sub_moments)
    assert product(cleared, tuple(reversed(chi_r))) \
        == product(denominator, denominator, tuple(reversed(chi_sub)))

    # The ten-vertex threshold is real for integer diagonal-two matrices:
    # the T_{2,3,7} Cartan matrix is indefinite but every deletion is PSD.
    edges = [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5),
             (5, 6), (6, 7), (7, 8), (8, 9)]
    cartan = [[2 * int(i == j) for j in range(10)] for i in range(10)]
    for i, j in edges:
        cartan[i][j] = cartan[j][i] = -1
    assert determinant(cartan) == -1 and signature(cartan) == (9, 1, 0)
    assert all(signature(principal(cartan, [j for j in range(10) if j != i]))[1] == 0
               for i in range(10))
    print("Verified mixed-norm orbit Gram, singular auxiliary form, a bounded expanding witness, and exact one-pair transfer.")


def main():
    check_nondivisible_orbit()
    check_mixed_periods()
    check_inverse_cc_realization()
    check_interlacing_normalizations()
    check_coupled_matrix_channels()
    r, reverse_c = check_two_expanding_pairs()
    check_nonsymmetric_two_channels(r, reverse_c)
    check_general_three_channels()
    check_root_lattice_dilations()
    check_even_divisible_channels()
    check_bounded_channel_witness()


if __name__ == "__main__":
    main()
