#!/usr/bin/env python3
"""Exact certificate for exterior-lorentz-obstruction.md, using only stdlib.

Coefficients are stored in ascending order. No root approximation, computer
algebra system, or unproved Galois-group identification is used. The script
checks the finite arithmetic certificates; the note supplies the deductions
from them, including the Galois orbit and Lorentz obstruction.
"""

from fractions import Fraction
from math import comb

from verify_tensor_geometry import (
    companion,
    matmul,
    power_sums,
    signature,
    trace_form,
    transform_trace_polynomial,
    transpose,
)


P = (1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 1, 1)
R = (1, 2, -13, -16, 19, 20, -8, -8, 1, 1)


def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c)


def subtract(a, b):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, value in enumerate(b):
        c[i] -= value
    return trim(c)


def derivative(a):
    return trim([i * a[i] for i in range(1, len(a))] or [0])


def evaluate(a, x):
    value = 0
    for coefficient in reversed(a):
        value = value * x + coefficient
    return value


def rational_remainder(a, b):
    a = trim([Fraction(x) for x in a])
    b = trim([Fraction(x) for x in b])
    assert b != [0]
    while a != [0] and len(a) >= len(b):
        offset = len(a) - len(b)
        factor = a[-1] / b[-1]
        for j, coefficient in enumerate(b):
            a[j + offset] -= factor * coefficient
        a = trim(a)
    return a


def sturm_chain(a):
    chain = [list(a), derivative(a)]
    while True:
        remainder = rational_remainder(chain[-2], chain[-1])
        if remainder == [0]:
            return chain
        # Multiplication by a positive scalar preserves a Sturm chain.
        scale = abs(remainder[-1])
        chain.append([-value / scale for value in remainder])


def sign(value):
    return (value > 0) - (value < 0)


def variations(signs):
    signs = [value for value in signs if value]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def sturm_variations(chain, point):
    if point == "-infinity":
        signs = [sign(a[-1]) * (-1) ** (len(a) - 1) for a in chain]
    elif point == "+infinity":
        signs = [sign(a[-1]) for a in chain]
    else:
        signs = [sign(evaluate(a, Fraction(point))) for a in chain]
    return variations(signs)


def mod_trim(a, prime):
    return trim([value % prime for value in a])


def mod_remainder(a, b, prime):
    a, b = mod_trim(a, prime), mod_trim(b, prime)
    assert b != [0]
    inverse = pow(b[-1], -1, prime)
    while a != [0] and len(a) >= len(b):
        offset = len(a) - len(b)
        factor = a[-1] * inverse % prime
        for j, coefficient in enumerate(b):
            a[j + offset] = (a[j + offset] - factor * coefficient) % prime
        a = trim(a)
    return a


def mod_gcd(a, b, prime):
    a, b = mod_trim(a, prime), mod_trim(b, prime)
    while b != [0]:
        a, b = b, mod_remainder(a, b, prime)
    inverse = pow(a[-1], -1, prime)
    return mod_trim([value * inverse for value in a], prime)


def mod_power(a, n, modulus, prime):
    result = [1]
    while n:
        if n & 1:
            result = mod_remainder(multiply(result, a), modulus, prime)
        n >>= 1
        if n:
            a = mod_remainder(multiply(a, a), modulus, prime)
    return result


def prime_divisors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result


def is_irreducible_mod(a, prime):
    """Rabin's criterion, tested by iterated Frobenius, not factor search."""
    a = mod_trim(a, prime)
    degree = len(a) - 1
    if degree == 0:
        return False
    x = mod_remainder([0, 1], a, prime)
    frobenius = x
    checks = {degree // divisor for divisor in prime_divisors(degree)}
    for i in range(1, degree + 1):
        frobenius = mod_power(frobenius, prime, a, prime)
        if i in checks and mod_gcd(subtract(frobenius, x), a, prime) != [1]:
            return False
    return frobenius == x


def check_factorization(a, factors, prime):
    product = [1]
    for factor in factors:
        assert is_irreducible_mod(factor, prime)
        product = multiply(product, factor)
    assert mod_trim(product, prime) == mod_trim(a, prime)
    assert mod_gcd(a, derivative(a), prime) == [1]


def check_trace_roots_and_galois_certificates():
    assert transform_trace_polynomial(P) == R
    chain = sturm_chain(R)
    points = ("-infinity", -2, 2, "+infinity")
    counts = tuple(sturm_variations(chain, point) for point in points)
    assert evaluate(R, -2) and evaluate(R, 2)
    assert counts[0] - counts[3] == 7
    assert counts[1] - counts[2] == 7
    print(f"Sturm variations at -infinity, -2, 2, +infinity: {counts}.")
    print("R has exactly seven real roots, all in (-2, 2).")

    check_factorization(R, [R], 2)
    factors17 = [(3, -6, 1), (6, 7, 2, 2, 4, -3, 7, 1)]
    factors31 = [(-3, 1), (10, 13, -12, -9, 1, 4, 4, 4, 1)]
    check_factorization(R, factors17, 17)
    check_factorization(R, factors31, 31)
    p_factors31 = [
        (11, 1), (-14, 1),
        (1, 4, 12, 1, -9, 2, 15, 11, -13, 11, 15, 2, -9, 1, 12, 4, 1),
    ]
    check_factorization(P, p_factors31, 31)
    print("Verified squarefree irreducible factor degrees:")
    print("  R mod 2: (9); R mod 17: (2, 7); R mod 31: (1, 8).")
    print("  P mod 31: (1, 1, 16).")


def polynomial_from_power_sums(s):
    """Monic degree-len(s)-1 polynomial, when s[0] equals that degree."""
    degree = len(s) - 1
    assert s[0] == degree
    descending = [1]
    for j in range(1, degree + 1):
        numerator = -sum(descending[j - i] * s[i] for i in range(1, j + 1))
        assert numerator % j == 0
        descending.append(numerator // j)
    return list(reversed(descending))


def divide_by_y_minus_one(a):
    assert evaluate(a, 1) == 0
    quotient = [0] * (len(a) - 1)
    quotient[-1] = a[-1]
    for i in range(len(quotient) - 1, 0, -1):
        quotient[i - 1] = a[i] + quotient[i]
    assert -quotient[0] == a[0]
    assert multiply(quotient, [-1, 1]) == a
    return quotient


def check_exterior_polynomial():
    degree = comb(len(P) - 1, 2)
    s = power_sums(P, 2 * degree)
    wedge_traces = []
    for n in range(degree + 1):
        numerator = s[n] * s[n] - s[2 * n]
        assert numerator % 2 == 0
        wedge_traces.append(numerator // 2)
    exterior_characteristic = polynomial_from_power_sums(wedge_traces)
    # Check the reconstructed polynomial by its independent Newton recurrence.
    assert power_sums(exterior_characteristic, degree) == wedge_traces
    q = exterior_characteristic
    for _ in range(9):
        q = divide_by_y_minus_one(q)
    assert len(q) - 1 == 144
    assert q == list(reversed(q))
    assert q[0] == q[-1] == 1
    assert evaluate(q, 1) == -5537520119
    assert mod_gcd(q, derivative(q), 3) == [1]
    print("The exterior-square polynomial is (y-1)^9 Q(y), deg Q = 144.")
    print("Q is reciprocal, Q(1) = -5537520119, and Q mod 3 is squarefree.")
    return q


def graeffe(a):
    """The monic polynomial whose roots are squares of the roots of a."""
    squared_even = multiply(a[::2], a[::2])
    squared_odd = [0] + multiply(a[1::2], a[1::2])
    return [(-1) ** (len(a) - 1) * value
            for value in subtract(squared_even, squared_odd)]


def check_measure_bounds():
    a = list(P)
    steps = 13
    for _ in range(steps):
        a = graeffe(a)
        assert len(a) == len(P) and a[-1] == 1
    power = 2 ** steps
    # max |a_j| / binom(d,j) <= M(a) <= ||a||_2; M(a) = M(P)^power.
    lower_certificates = [
        j for j, coefficient in enumerate(a)
        if abs(coefficient) * 5 ** power > comb(18, j) * 6 ** power
    ]
    assert lower_certificates
    assert sum(value * value for value in a) * 100 ** (2 * power) < 121 ** (2 * power)
    print("Thirteen exact Graeffe steps certify 6/5 < M(P) < 121/100.")
    print(f"Lower-bound coefficient witnesses: {lower_certificates}.")


def check_trace_form():
    c, h = companion(P), trace_form(P)
    assert matmul(matmul(transpose(c), h), c) == h
    assert signature(h) == (16, 2, 0)
    exterior_positive = comb(16, 2) + comb(2, 2)
    exterior_negative = 16 * 2
    assert (exterior_positive, exterior_negative) == (121, 32)
    assert 1 + 2 * 14 == 29
    assert 144 - 2 * 29 == 86
    print("The integral trace form has signature (16, 2); its exterior square (121, 32).")
    print("The Galois-orbit root count in the proof is (outside, inside, unit) = (29, 29, 86).")


def main():
    check_trace_roots_and_galois_certificates()
    check_exterior_polynomial()
    check_measure_bounds()
    check_trace_form()
    print("All exact arithmetic certificates passed.")


if __name__ == "__main__":
    main()
