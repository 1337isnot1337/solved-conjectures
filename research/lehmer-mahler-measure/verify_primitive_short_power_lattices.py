"""Exact constants for the saturated short-power lattice bound."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def sign_product():
    """Multiply the sixteen linear forms after setting the first variable to one."""
    zero = (0, 0, 0, 0)
    coefficients = {zero: 1}
    for signs in product((-1, 1), repeat=4):
        updated = defaultdict(int, coefficients)
        for powers, coefficient in coefficients.items():
            for variable, sign in enumerate(signs):
                term = list(powers)
                term[variable] += 1
                updated[tuple(term)] += coefficient * sign
        coefficients = {term: value for term, value in updated.items() if value}
    return coefficients


def square_length(coefficients):
    squared = defaultdict(int)
    for left, a in coefficients.items():
        for right, b in coefficients.items():
            term = tuple(i + j for i, j in zip(left, right))
            squared[term] += a * b
    return sum(bool(value) for value in squared.values()), sum(map(abs, squared.values()))


def main():
    coefficients = sign_product()
    terms, length = square_length(coefficients)
    assert (len(coefficients), terms, length) == (495, 4845, 2_837_008_385)
    # exp(x) <= 1/(1-x), used at x = 32/1600 and x = 2/1600.
    assert length * Fraction(50, 49) < 2**32
    angular = Fraction(15, 2 * 40) + Fraction(2, 1600)
    odd_bound = Fraction(800, 799) * Fraction(5, 9) * (1 + 4 * angular + Fraction(20, 1600))
    assert odd_bound < 1
    for p in (3, 5, 7, 11, 23, 101):
        centered = [Fraction(min(j, p - j), p) for j in range(1, p)]
        assert sum(c * c for c in centered) / (p - 1) == Fraction(p + 1, 12 * p)

    frequencies = defaultdict(int)
    for signs in product((-1, 1), repeat=6):
        squared_modulus = sum(signs[:3]) ** 2 + sum(signs[3:]) ** 2
        frequencies[squared_modulus] += 1
    assert frequencies == {2: 36, 10: 24, 18: 4}
    assert 2**9 * 10**6 * 18 > 4**16
    # Count coefficient words of Hamming weight <= 2 in a small prime alphabet.
    n, p = 5, 3
    words = sum(sum(bool(digit) for digit in word) <= 2 for word in product(range(p), repeat=n))
    assert words == 1 + (p - 1) * n + (p - 1) ** 2 * comb(n, 2)
    print(f"Five-sign product: {len(coefficients)} terms; square: {terms} terms, length {length}.")
    print(f"Odd-prime norm upper bound {odd_bound} < 1. Six-sign barrier and word counts passed.")


if __name__ == "__main__":
    main()
