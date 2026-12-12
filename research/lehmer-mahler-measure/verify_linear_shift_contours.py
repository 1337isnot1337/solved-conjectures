#!/usr/bin/env python3
"""Exact arithmetic checks for linear-shift-contours.md; stdlib only.

The analytic contour proof applies to all degrees. This replay verifies
its rational constants and independently checks the trinomial root count
in finite degrees using the classical Schur--Cohn inertia theorem.
"""

from fractions import Fraction
from math import factorial

from verify_tensor_geometry import matmul, signature, transpose


def exponential_partial_sum(x, degree):
    return sum((Fraction(x ** j, factorial(j)) for j in range(degree + 1)),
               Fraction(0))


def check_constants():
    # Archimedes' classical bound pi < 22/7 implies pi**2 < 10.
    assert Fraction(22, 7) ** 2 < 10
    e5_lower = exponential_partial_sum(5, 7)
    e9_lower = exponential_partial_sum(9, 14)
    assert e5_lower == Fraction(2701, 21) > 128
    assert e9_lower == Fraction(2786504767303, 358758400) > 7681
    nearest_bound = Fraction(9, 2)
    remaining_bound = Fraction(100, 9)
    assert nearest_bound + remaining_bound == Fraction(281, 18)
    assert Fraction(500, 24) > nearest_bound + remaining_bound + 5
    loss = Fraction(1, 12) + Fraction(1, 127)
    assert loss == Fraction(139, 1524)
    theta_lower = Fraction(331, 250)
    assert theta_lower > 1 and theta_lower ** 3 - theta_lower - 1 < 0
    final_lower = theta_lower * (1 - loss)
    assert final_lower == Fraction(458435, 381000) > Fraction(6, 5)
    print("Verified exact Taylor certificates, contour constants, and Mahler bound > 6/5.")


def check_unrestricted_radii_constants():
    # exp(1/12) < 1/(1-1/12), by comparison with a geometric series.
    exponential_upper = Fraction(12, 11)
    assert exponential_upper < Fraction(3, 2)
    assert 7 * exponential_upper < 8 < exponential_partial_sum(3, 2)
    sinh3_lower = sum((Fraction(3 ** j, factorial(j)) for j in (1, 3, 5, 7)),
                      Fraction(0))
    assert sinh3_lower > 3 * Fraction(22, 7)
    # These two coefficients certify the strict margin for every H >= 0.
    constant_margin = Fraction(200, 24) - 5 - Fraction(37, 12)
    harmonic_margin = Fraction(10, 24) - Fraction(22, 7) / 8
    assert constant_margin == Fraction(1, 4)
    assert harmonic_margin == Fraction(1, 42) > 0
    print("Verified radial-maximization bounds and shift margin for all nonnegative H.")


def schur_cohn_form(p):
    """For ascending real coefficients: nonsingular form has inertia (in, out)."""
    d = len(p) - 1
    leading = list(reversed(p))
    a = [[leading[j - i] if j >= i else 0 for j in range(d)] for i in range(d)]
    b = [[leading[d - (j - i)] if j >= i else 0 for j in range(d)]
         for i in range(d)]
    aa, bb = matmul(transpose(a), a), matmul(transpose(b), b)
    return [[aa[i][j] - bb[i][j] for j in range(d)] for i in range(d)]


def check_trinomial_counts():
    for d in range(3, 41):
        p = [-1, -1] + [0] * (d - 2) + [1]
        k = 1 + 2 * ((2 * d - 1) // 6)
        assert signature(schur_cohn_form(p)) == (d - k, k, 0)
        assert 3 * k >= d and k <= d - 1
        assert p != p[::-1] and p != [-x for x in p[::-1]]
    print("Verified exterior-root count for x^d-x-1 in degrees 3 through 40 by exact inertia.")


def main():
    check_constants()
    check_unrestricted_radii_constants()
    check_trinomial_counts()
    print("All finite arithmetic certificates passed; the analytic proof is in the note.")


if __name__ == "__main__":
    main()
