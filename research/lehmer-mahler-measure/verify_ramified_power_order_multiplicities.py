"""Exact checks at prime-power times for ramified residue fibers."""

from fractions import Fraction
from math import comb

from verify_prime_time_power_order_growth import index, valuation


def poly_product(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def split_polynomial(roots):
    coeffs = [1]
    for a in roots:
        coeffs = poly_product(coeffs, [-a, 1])
    return coeffs


def check_indices():
    count = 0
    # The coefficients agree with the indicated split multiset modulo p.
    # The constant stays a unit after adding the interior term.
    for p, residues in ((2, [1] * 4), (3, [1] * 4), (5, [1] * 4),
                        (7, [1] * 4), (3, [1] * 4 + [-1] * 2),
                        (5, [1] * 2 + [-1] * 2)):
        coeffs = split_polynomial(residues)
        coeffs[len(residues) // 2] += p
        if p == 2:
            assert index(coeffs, 2) and index(coeffs, 4) == 0
            coeffs[1] -= p ** 2
            coeffs[-2] -= p ** 2
        for a in (1, 2, 3):
            q = p ** a
            n = index(coeffs, q)
            assert n != 0
            local = 0
            for z in {v % p for v in residues}:
                m = sum(v % p == z for v in residues)
                local += m * (m - 1) * min(1, Fraction(q - 1, m))
            assert 2 * valuation(n, p) >= local
            count += 1
    return count


def check_recursion():
    count = 0
    for p in (2, 3, 5, 7, 11):
        for m in range(1, 65):
            depth = Fraction(1, m)
            increase = Fraction(0)
            for a in range(1, 9):
                step = min(1, (p - 1) * depth)
                increase += step
                depth += step
                assert increase >= min(1, Fraction(p ** a - 1, m))
                count += 1
    return count


def eval_at(coeffs, x):
    return sum(c * x ** k for k, c in enumerate(coeffs))


def check_lehmer():
    coeffs = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    derivative = [k * c for k, c in enumerate(coeffs) if k]
    assert eval_at(coeffs, 17) % 23 == 0
    assert eval_at(derivative, 17) % 23 != 0
    assert pow(17, 11, 23) == 22
    # Freshman's dream for the whole polynomial, including exponent collisions.
    expected = [c % 2 for c in coeffs]
    for k in range(1, 6):
        expected = [c % 2 for c in poly_product(expected, expected)]
        assert all(expected[(2 ** k) * j] == int(c % 2) for j, c in enumerate(coeffs))
        assert all(not c for j, c in enumerate(expected) if j % (2 ** k))
    # The 2-adic base example is (X-1)^4+2X^2 before translation.
    assert [(-1) ** (4-i) * comb(4, i) + 2 * (i == 2) for i in range(5)] == [1, -4, 8, -4, 1]
    return 5


if __name__ == "__main__":
    print("Ramified power-order indices:", check_indices())
    print("Prime-power valuation recursions:", check_recursion())
    print("Lehmer dyadic reductions and the nonsquare place:", check_lehmer())
