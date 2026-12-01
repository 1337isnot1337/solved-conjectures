"""Compare the moving-exponent criterion with rational factorization via python-flint."""

from fractions import Fraction
from math import gcd, isqrt

from flint import fmpz_poly


def lucas_value(trace, index):
    previous, current = 2, trace
    for _ in range(1, index):
        previous, current = current, trace * current + previous
    return current


def predicted_reducible(coefficient, exponent):
    numerator, denominator = coefficient.as_integer_ratio()
    discriminant = numerator**2 + 4 * denominator**2
    if isqrt(discriminant) ** 2 == discriminant:
        return True

    denominator_exponent = denominator.bit_length() - 1
    for prime in (3, 5, 7, 11):  # All possible odd prime divisors for exponent <= 12.
        if exponent % prime or denominator_exponent % prime:
            continue
        trace_denominator = 2 ** (denominator_exponent // prime)
        trace_numerator = 1
        while trace_numerator**prime <= numerator:
            if gcd(trace_numerator, trace_denominator) == 1:
                trace = Fraction(trace_numerator, trace_denominator)
                if lucas_value(trace, prime) == coefficient:
                    return True
            trace_numerator += 1
    return False


def check():
    checked = 0
    reducible = 0
    for cofactor in range(1, 98, 2):
        for shift in range(-6, 5):
            coefficient = cofactor * Fraction(2) ** shift
            numerator, denominator = coefficient.as_integer_ratio()
            for exponent in range(1, 13):
                coefficients = [0] * (2 * exponent + 1)
                coefficients[0] = -denominator
                coefficients[exponent] = -numerator
                coefficients[-1] = denominator
                _, factors = fmpz_poly(coefficients).factor()
                actual = sum(multiplicity for _, multiplicity in factors) > 1
                if actual != predicted_reducible(coefficient, exponent):
                    raise AssertionError((cofactor, shift, exponent, factors))
                checked += 1
                reducible += actual
    print(f"Checked {checked} polynomials, including {reducible} reducible ones.")


if __name__ == "__main__":
    check()
