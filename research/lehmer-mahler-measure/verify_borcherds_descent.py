#!/usr/bin/env python3
"""Exact arithmetic controls for the bounded Borcherds wall search.

Checks the quartic local obstruction, a successful change of invariant
form, finite-order positive padding, and compatible compression/descent
with complex exterior roots. Does not enumerate general wall sets or
test a universal Mahler claim.
Python standard library only; polynomial coefficients ascend.
"""

from fractions import Fraction as F

from verify_cyclotomic_root_sections import (
    add as polynomial_add, characteristic, product,
)
from verify_periodic_cusp_completion import enumerate_completions, minimal_period
from verify_tensor_geometry import (
    LEHMER, QUARTIC, companion, determinant, eval_poly, identity, matmul, matpow,
    signature, trace_form, transform_trace_polynomial, transpose,
)
from verify_unit_cusp_gap import inverse


def add(a, b, multiplier=1):
    return [[x + multiplier*y for x, y in zip(ar, br)]
            for ar, br in zip(a, b)]


def scale(a, factor):
    return [[factor*x for x in row] for row in a]


def mod(a, prime):
    return [[int(x) % prime for x in row] for row in a]


def pair(a, j, b):
    return matmul(matmul(transpose(a), j), b)[0][0]


def block_diagonal(a, b):
    return ([list(row)+[0]*len(b) for row in a]
            + [[0]*len(a)+list(row) for row in b])


def reflected(c, j, a):
    norm = pair(a, j, a)
    assert norm
    reflection = add(identity(len(c)),
                     matmul(a, matmul(transpose(a), j)), -F(2, norm))
    assert matmul(matmul(transpose(reflection), j), reflection) == j
    return matmul(reflection, c)


def check_laurent_identity(c, j, a):
    """Compare exact characteristic polynomials with orbit correlations."""
    d = len(c)
    denominator = tuple(reversed(characteristic(c)))
    numerator = tuple(reversed(characteristic(reflected(c, j, a))))
    orbit, norm, moments = a, pair(a, j, a), [F(1)]
    for _ in range(2*d):
        orbit = matmul(c, orbit)
        moments.append(2*pair(a, j, orbit)/norm)
    for k in range(2*d+1):
        coefficient = sum(denominator[i]*moments[k-i]
                          for i in range(min(k, d)+1))
        assert coefficient == (numerator[k] if k <= d else 0)
    assert all(x.denominator == 1 for x in numerator) == all(
        x.denominator == 1 for x in moments[1:d+1])
    return tuple(moments[1:d+1])


def check_positive_padding():
    c, j = companion(QUARTIC), trace_form(QUARTIC)
    residues = (F(2, 3), F(2, 3), F(0), F(2, 3))
    completions, stats = enumerate_completions(
        residues, F(2, 3), max_nodes=1000, max_depth=30)
    expected = (F(2, 3), F(-1, 3), F(0), F(-1, 3))
    assert completions == {expected}
    assert stats.max_depth == 4 and stats.tested_prefixes == 7
    r = [[-1, 0, 0], [0, 0, -1], [0, 1, 0]]
    padded_c = block_diagonal(c, r)
    padded_j = scale(block_diagonal(j, identity(3)), F(1, 3))
    a = [[1], [0], [0], [0], [1], [1], [0]]
    assert signature(padded_j) == (6, 1, 0)
    assert check_laurent_identity(padded_c, padded_j, a) == (0, 1, 2, 3, 5, 9, 14)
    orbit, columns = a, []
    for _ in range(7):
        columns.append([row[0] for row in orbit])
        orbit = matmul(padded_c, orbit)
    basis = transpose(columns)
    assert abs(determinant(basis)) == 54
    gram = matmul(matmul(transpose(basis), padded_j), basis)
    assert all(F(x).denominator == 1 for row in gram for x in row)
    assert all(gram[i][i] == 2 for i in range(7))
    action = matmul(matmul(inverse(basis), padded_c), basis)
    assert all(F(x).denominator == 1 for row in action for x in row)
    descent = reflected(padded_c, padded_j, a)
    assert characteristic(descent) == (-1, 0, 0, 0, 0, 0, 0, 1)
    assert matpow(descent, 7) == identity(7)
    print("Verified the unique quartic M=3 padding and its order-seven descent.")


def check_small_house_padding_rejections():
    # An actual norm-two crossing root in the Lehmer E10 Coxeter model.
    n = 10
    j = scale(identity(n), 2)
    edges = [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5),
             (5, 6), (6, 7), (7, 8), (8, 9)]
    for u, v in edges:
        j[u][v] = j[v][u] = -1
    c = identity(n)
    for i in range(n):
        reflection = identity(n)
        reflection[i] = [reflection[i][k]-j[i][k] for k in range(n)]
        c = matmul(c, reflection)
    a = [[int(i == 0)] for i in range(n)]
    assert characteristic(c) == LEHMER
    assert signature(j) == (9, 1, 0)
    assert matmul(matmul(transpose(c), j), c) == j
    assert eval_poly(LEHMER, 1) < 0 < eval_poly(LEHMER, F(5, 4))
    assert F(5, 4)**3-F(5, 4)-1 < 0  # tau < 5/4 < the plastic number.
    # Removing the first reflection leaves the finite A1+A2+A6 product.
    # Its loss of the expanding pair forces the root's boost norm positive:
    # a zero boost norm retains tau, and a negative one creates a larger root.
    terminal = reflected(c, j, a)
    assert matpow(terminal, 42) == identity(n)
    for modulus, expected_period, expected_nodes, expected_depth in (
            (2, 31, 51, 9), (3, 164, 201, 13)):
        orbit, residues = a, []
        while True:
            residues.append((-F(pair(a, j, orbit), modulus)) % 1)
            orbit = [[int(x) % modulus] for row in matmul(c, orbit) for x in row]
            if orbit == a:
                break
            assert len(residues) <= 10000, "Control residue-period guard"
        residues = tuple(residues[:minimal_period(residues)])
        assert len(residues) == expected_period
        mass = 2-F(2, modulus)
        completions, stats = enumerate_completions(
            residues, mass, max_nodes=1000, max_depth=30)
        assert not completions
        assert stats.tested_prefixes == expected_nodes
        assert stats.max_depth == expected_depth
        print(f"Lehmer M={modulus}, mass={mass}: exhaustive rejection "
              f"after {stats.tested_prefixes} prefixes, depth {stats.max_depth}.")


def check_norm_one_compression():
    # A norm-one crossing root above the plastic bound, with Pisot quotient 2.
    c = companion((1, -4, 1))
    j = [[1, 2], [2, 1]]
    a = [[1], [0]]
    projection = add(identity(2), matmul(a, matmul(transpose(a), j)), -1)
    assert signature(j) == (1, 1, 0)
    assert matmul(matmul(transpose(c), j), c) == j
    assert pair(a, j, a) == 1
    assert characteristic(matmul(projection, c)) == (0, -2, 1)
    print("Verified the norm-one compression control: z(z-2).")


def check_unrestricted_search_guard():
    # The identity Toeplitz kernel is a nonperiodic completion of these data.
    # Without the stated periodicity hypotheses, a guard must not mean rejection.
    try:
        enumerate_completions((0,), 1, max_nodes=1000, max_depth=4)
    except RuntimeError as error:
        assert "exhaustion not established" in str(error)
    else:
        raise AssertionError("A nonperiodic completion was silently discarded")


def polynomial_division(a, b):
    """Exact ascending-coefficient division, used for lcm and secular terms."""
    a, b = list(map(F, a)), list(map(F, b))
    while len(a) > 1 and not a[-1]:
        a.pop()
    while len(b) > 1 and not b[-1]:
        b.pop()
    assert any(b)
    quotient = [F(0)]*max(1, len(a)-len(b)+1)
    while any(a) and len(a) >= len(b):
        shift, coefficient = len(a)-len(b), a[-1]/b[-1]
        quotient[shift] = coefficient
        for i, value in enumerate(b):
            a[shift+i] -= coefficient*value
        while len(a) > 1 and not a[-1]:
            a.pop()
    while len(quotient) > 1 and not quotient[-1]:
        quotient.pop()
    return tuple(quotient), tuple(a)


def polynomial_lcm(a, b):
    x, y = tuple(a), tuple(b)
    while any(y):
        x, y = y, polynomial_division(x, y)[1]
    gcd = tuple(F(t)/x[-1] for t in x)
    result, remainder = polynomial_division(product(a, b), gcd)
    assert not any(remainder)
    assert result[-1] == 1
    assert all(t.denominator == 1 for t in result)
    return tuple(int(t) for t in result)


def check_binomial_certificate(p, modulus, blocks, negative_index=1):
    """Build the positive orbit and check the full reflected polynomial."""
    n = len(p)-1
    assert n % 2 == 0 and modulus > n//2
    factors = [(-epsilon,)+(0,)*(d-1)+(1,)
               for d, epsilon, _ in blocks]
    congruence = product(*(factor for factor, (_, _, exponent)
                          in zip(factors, blocks) for _ in range(exponent)))
    assert len(congruence) == len(p)
    assert all((x-y) % modulus == 0 for x, y in zip(p, congruence))
    budget = sum((d*e+modulus-1)//modulus for d, _, e in blocks)
    assert 1 <= budget <= 2
    coefficients = [
        modulus*((d*e+modulus-1)//modulus)-d*e
        for d, _, e in blocks
    ]
    fixed = modulus*(2-budget)
    assert n+sum(coefficients)+fixed == 2*modulus

    c, j, a, auxiliary = companion(p), trace_form(p), [[1]]+[[0]]*(n-1), (1,)
    assert signature(j) == (n-negative_index, negative_index, 0)
    for factor, coefficient, (d, _, _) in zip(factors, coefficients, blocks):
        if not coefficient:
            continue
        c = block_diagonal(c, companion(factor))
        j = block_diagonal(j, scale(identity(d), coefficient))
        a += [[1]]+[[0]]*(d-1)
        auxiliary = polynomial_lcm(auxiliary, factor)
    if fixed:
        c = block_diagonal(c, [[1]])
        j = block_diagonal(j, [[fixed]])
        a += [[1]]
        auxiliary = polynomial_lcm(auxiliary, (-1, 1))
    j = scale(j, F(1, modulus))
    full = product(p, auxiliary)
    degree = len(full)-1
    assert degree <= 2*n+1
    assert budget == 1 or degree <= 2*n

    orbit, columns = a, []
    for _ in range(degree):
        columns.append([row[0] for row in orbit])
        orbit = matmul(c, orbit)
    basis = transpose(columns)
    gram = matmul(matmul(transpose(basis), j), basis)
    cyclic = companion(full)
    assert determinant(gram)
    assert signature(gram) == (degree-negative_index, negative_index, 0)
    assert all(F(x).denominator == 1 for row in gram for x in row)
    assert all(gram[i][i] == 2 for i in range(degree))
    assert matmul(c, basis) == matmul(basis, cyclic)
    assert matmul(matmul(transpose(cyclic), gram), cyclic) == gram

    numerator = product(auxiliary, tuple((i-n)*x for i, x in enumerate(p)))
    for factor, coefficient, (_, epsilon, _) in zip(factors, coefficients, blocks):
        if coefficient:
            quotient, remainder = polynomial_division(auxiliary, factor)
            assert not any(remainder)
            term = product(p, quotient)
            numerator = polynomial_add(numerator,
                                       tuple(coefficient*epsilon*x for x in term))
    if fixed:
        quotient, remainder = polynomial_division(auxiliary, (-1, 1))
        assert not any(remainder)
        numerator = polynomial_add(numerator,
                                   tuple(fixed*x for x in product(p, quotient)))
    expected = polynomial_add(full, tuple(F(x, modulus) for x in numerator))
    assert all(F(x).denominator == 1 for x in expected)
    root = [[1]]+[[0]]*(degree-1)
    assert characteristic(reflected(cyclic, gram, root)) == expected
    check_laurent_identity(cyclic, gram, root)
    return auxiliary, expected, degree, len(c)


def check_two_binomial_lifting():
    # Original positive control, now through the general exact formula.
    auxiliary, reflected_polynomial, degree, ambient = check_binomial_certificate(
        QUARTIC, 3, ((1, -1, 2), (2, -1, 1)))
    assert auxiliary == (1, 1, 1, 1)
    assert reflected_polynomial == (-1, 0, 0, 0, 0, 0, 0, 1)
    assert degree == ambient == 7

    # A genuine composite modulus; active binomials share the fixed eigenvalue.
    p = (1, -5, 0, -5, 1)
    auxiliary, reflected_polynomial, degree, ambient = check_binomial_certificate(
        p, 4, ((1, 1, 1), (3, 1, 1)))
    assert auxiliary == (-1, 0, 0, 1)
    assert reflected_polynomial == product((1, 1), (1, -4, 1, -6, 1, -4, 1))
    assert degree == 7 and ambient == 8
    source_trace = transform_trace_polynomial(p)
    reflected_trace = transform_trace_polynomial((1, -4, 1, -6, 1, -4, 1))
    assert source_trace == (-2, -5, 1)
    assert reflected_trace == (2, -2, -4, 1)
    assert all(eval_poly(reflected_trace, r) != 0 for r in (-2, -1, 1, 2))
    assert eval_poly(reflected_trace, -1) < 0 < eval_poly(reflected_trace, 0)
    assert eval_poly(reflected_trace, 1) < 0
    assert eval_poly(reflected_trace, 2) < 0 < eval_poly(reflected_trace, 5)
    # At the original outlying trace lambda, the reflected cubic is 5lambda+4>0.
    assert polynomial_division(reflected_trace, source_trace)[1] == (4, 5)

    # The same source also checks the optional fixed line and sharp rank bound.
    auxiliary, reflected_polynomial, degree, ambient = check_binomial_certificate(
        p, 5, ((4, -1, 1),))
    assert auxiliary == (-1, 1, 0, 0, -1, 1)
    assert reflected_polynomial == product(
        (1, 1), (1, -5, 4, -6, 4, -6, 4, -5, 1))
    assert degree == ambient == 9
    print("Verified two-binomial lifting: composite modulus, overlaps, fixed line.")


def check_complex_exterior_descent():
    # A non-compositional reciprocal quartic with two nonreal exterior roots.
    p = (1, -1, 3, -1, 1)
    assert transform_trace_polynomial(p) == (1, -1, 1)
    assert (-1)**2-4*1 < 0  # Trace roots are nonreal; no root is on the unit circle.
    auxiliary, result, degree, ambient = check_binomial_certificate(
        p, 3, ((1, 1, 1), (3, 1, 1)), negative_index=2)
    cyclotomic = product((1, 1), (1, -1, 1), (1, -1, 1))
    assert auxiliary == (-1, 1) and result == cyclotomic
    assert degree == ambient == 5
    c = block_diagonal(companion(p), [[1]])
    j = scale(block_diagonal(trace_form(p), [[2]]), F(1, 3))
    a = [[1], [0], [0], [0], [1]]
    b = reflected(c, j, a)
    nilpotent = add(matpow(b, 6), identity(5), -1)
    assert any(x for row in nilpotent for x in row)
    assert matmul(nilpotent, nilpotent) == [[0]*5 for _ in range(5)]
    assert characteristic(b) == cyclotomic

    # A compatible integral unit orbit in signature (6,2).
    p = (1, 5, 10, 5, 1)
    cycle = (1, 0, 0, 0, 1)
    assert transform_trace_polynomial(p) == (8, 5, 1)
    assert 5**2-4*8 < 0
    c = block_diagonal(companion(p), companion(cycle))
    j = scale(block_diagonal(trace_form(p), identity(4)), F(1, 5))
    a = [[1], [0], [0], [0], [1], [0], [0], [0]]
    assert pair(a, j, a) == 1
    assert matmul(matmul(transpose(c), j), c) == j
    orbit, columns = a, []
    for _ in range(8):
        columns.append([row[0] for row in orbit])
        orbit = matmul(c, orbit)
    basis = transpose(columns)
    assert determinant(basis)
    gram = matmul(matmul(transpose(basis), j), basis)
    assert signature(gram) == (6, 2, 0)
    assert all(F(x).denominator == 1 for row in gram for x in row)
    assert all(gram[i][i] == 1 for i in range(8))
    q = product(p, cycle)
    cyclic = companion(q)
    assert matmul(c, basis) == matmul(basis, cyclic)
    root = [[1]]+[[0]]*7
    projection = add(identity(8), matmul(root, matmul(transpose(root), gram)), -1)
    d = (1, 4, 3, 1, 2, 6, 4, 1)
    assert characteristic(matmul(projection, cyclic)) == (0,)+d
    assert polynomial_add(product((0, 1), d), tuple(reversed(d))) == q
    assert len(polynomial_lcm(q, d)) == len(q)+len(d)-1
    derivative = tuple(i*p[i] for i in range(1, len(p)))
    numerator = polynomial_add(product(cycle, derivative), product(p, (0, 0, 0, 1)))
    assert tuple(F(x, 5) for x in numerator) == d
    print("Verified complex-exterior compression and nonsemisimple measure-one descent.")


def run_checks():
    c, j = companion(QUARTIC), trace_form(QUARTIC)
    j = [[F(x) for x in row] for row in j]
    t = add(c, inverse(c))
    assert signature(j) == (3, 1, 0)
    assert matmul(matmul(transpose(c), j), c) == j
    assert pair([[1], [0], [-1], [0]], j, [[1], [0], [-1], [0]]) == 2

    # Uniform local certificate: every rational isotropic M_k requires k=7 mod13.
    r = [[1, 7], [6, 4], [1, 0], [0, 1]]
    a = [[4, 1], [1, 4]]
    b = [[1, 4], [4, 8]]
    assert mod(matmul(j, t), 13) == mod(scale(j, 7), 13)
    assert mod(matmul(j, r), 13) == [[0, 0]]*4
    change = [[1, 0, 1, 7], [0, 1, 6, 4],
              [0, 0, 1, 0], [0, 0, 0, 1]]
    assert mod(matmul(matmul(transpose(change), j), change), 13) == [
        [4, 1, 0, 0], [1, 4, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
    rjr = scale(matmul(matmul(transpose(r), j), r), F(1, 13))
    rjtr = scale(matmul(matmul(transpose(r), matmul(j, t)), r), F(1, 13))
    assert all(x.denominator == 1 for row in rjr+rjtr for x in row)
    assert mod(rjr, 13) == b
    assert mod(rjtr, 13) == mod(scale(b, 7), 13)
    squares = {x*x % 13 for x in range(13)}
    assert (a[0][1]**2-a[0][0]*a[1][1]) % 13 == 11 not in squares
    assert (b[0][1]**2-b[0][0]*b[1][1]) % 13 == 8 not in squares
    print("Verified the uniform mod-13/radical-mod-169 obstruction.")

    e = [[F(1)], [F(0)], [F(0)], [F(0)]]
    assert check_laurent_identity(c, j, e) == (F(1, 2), F(3, 2), F(7, 2), F(7, 2))
    assert characteristic(reflected(c, j, e)) == (-1, F(1, 2), 0, F(-1, 2), 1)

    # Change the invariant form, not just the lattice for the original form.
    j1 = scale(matmul(j, add(scale(identity(4), 6), t)), F(1, 13))
    assert j1 == [[2, 1, 2, 4], [1, 2, 1, 2], [2, 1, 2, 1], [4, 2, 1, 2]]
    assert signature(j1) == (3, 1, 0)
    assert matmul(matmul(transpose(c), j1), c) == j1
    assert check_laurent_identity(c, j1, e) == (1, 2, 4, 5)
    assert characteristic(reflected(c, j1, e)) == (-1, 0, 0, 0, 1)
    v = matmul(inverse(add(identity(4), c, -1)), e)
    assert v == [[2], [1], [0], [-1]]
    assert pair(v, j1, v) == -4
    assert pair(v, j1, matmul(c, v)) == -5
    print("Verified the changed-form integral reflection and terminal unit cusp.")
    check_norm_one_compression()
    check_positive_padding()
    check_small_house_padding_rejections()
    check_unrestricted_search_guard()
    check_two_binomial_lifting()
    check_complex_exterior_descent()


if __name__ == "__main__":
    run_checks()
