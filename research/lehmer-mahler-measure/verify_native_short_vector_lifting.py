"""Exact tests in Z[alpha] for alpha^2 = alpha + 1."""

from fractions import Fraction
from itertools import combinations, product


def powers(count):
    entries = []
    constant, linear = 1, 0
    for _ in range(count):
        entries.append((constant, linear))
        constant, linear = linear, constant + linear
    return entries


def evaluate(vector, basis):
    return tuple(sum(value * basis[site][i] for site, value in vector) for i in (0, 1))


def ideal_contains(vector, basis):
    # Multiplication by Phi_p(alpha) has columns (a,b) and (b,a+b).
    a, b = map(sum, zip(*basis))
    determinant = a * (a + b) - b * b
    u, v = evaluate(vector, basis)
    return ((a + b) * u - b * v) % determinant == (a * v - b * u) % determinant == 0


def largest_gap_rotations(vector, p):
    sites = sorted(site for site, _ in vector)
    gaps = [(end - start, end % p) for start, end in zip(sites, sites[1:] + [p + sites[0]])]
    maximum = max(length for length, _ in gaps)
    return [sorted(((site - first) % p, value) for site, value in vector)
            for length, first in gaps if length == maximum]


def first_minimum():
    p = 31
    basis = powers(p)
    outcomes = []
    candidates = 0
    for count in (1, 2, 3):
        for sites in combinations(range(p), count):
            for signs in product((-1, 1), repeat=count):
                vector = list(zip(sites, signs))
                lifts = largest_gap_rotations(vector, p)
                vanishing = [evaluate(lift, basis) == (0, 0) for lift in lifts]
                is_member = ideal_contains(vector, basis)
                assert all(result == is_member for result in vanishing)
                candidates += 1
                if is_member:
                    outcomes.append(Fraction(p * count - sum(signs) ** 2, p - 1))
    assert len(outcomes) == 2 * p and min(outcomes) == Fraction(46, 15)
    return candidates


def separated_multiple():
    p = 101
    basis = powers(p)
    coefficients = [(0, -1), (1, -1), (2, 1), (17, -1), (18, -1), (19, 1)]
    wrapped = [((site + 87) % p, value) for site, value in coefficients]
    assert ideal_contains(wrapped, basis)
    assert largest_gap_rotations(wrapped, p) == [coefficients]
    assert evaluate(coefficients[:3], basis) == evaluate(coefficients[3:], basis) == (0, 0)
    # The separating exponent gap is 15 and alpha^15 > 36 = b^d.
    a, b = basis[15]
    assert a + b > 36


if __name__ == '__main__':
    tested = first_minimum()
    separated_multiple()
    print(f'Checked {tested} signed vectors; 62 native lifts, minimum 46/15, and the two-piece lift.')
