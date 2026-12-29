"""Certify a polynomial minorant for the seven-phase logarithmic mean."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb


# The j-th entry is the coefficient of T_j(x/18 - 1), in units of 1/100000.
CHEBYSHEV = (
    111408, 63106, -45456, 301, -17573, -6656, -5928, -4796, 1117,
    -439, 5509, 3998, 7829, 7247, 8439, 8726, 7710, 8394, 6073, 6668,
    4015, 4262, 2044, 1989, 619, 496,
)
DEGREE = len(CHEBYSHEV) - 1


def power_coefficients():
    previous = [Fraction(0)] * (DEGREE + 1)
    current = [Fraction(1)] + [Fraction(0)] * DEGREE
    total = [Fraction(0)] * (DEGREE + 1)
    for j, coefficient in enumerate(CHEBYSHEV):
        for i, value in enumerate(current):
            total[i] += coefficient * value / 100000
        if j == 0:
            next_poly = [Fraction(-1), Fraction(1, 18)] + [Fraction(0)] * (DEGREE - 1)
        else:
            next_poly = [
                (current[i - 1] / 9 if i else 0) - 2 * current[i] - previous[i]
                for i in range(DEGREE + 1)
            ]
        previous, current = current, next_poly
    return total


def bernstein_coefficients(poly, a, b):
    """Expand Q(a + (b-a)t) in the degree-n Bernstein basis in t."""
    powers = [
        (b - a)**j * sum(poly[k] * comb(k, j) * a**(k - j) for k in range(j, DEGREE + 1))
        for j in range(DEGREE + 1)
    ]
    return [
        sum(powers[j] * Fraction(comb(i, j), comb(DEGREE, j)) for j in range(i + 1))
        for i in range(DEGREE + 1)
    ]


def bisect_bernstein(coefficients):
    left, right = [], []
    row = coefficients
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(x + y) / 2 for x, y in zip(row, row[1:])]
    return left, right[::-1]


def atanh_lower(x):
    return sum(x**(2*j + 1) / (2*j + 1) for j in range(8))


@cache
def target_lower(x):
    """Rational lower bound for (1/2) log max(1,x) at a rational endpoint."""
    if x <= 1:
        return Fraction(0)
    power = 0
    while x >= 2:
        power += 1
        x /= 2
    return power * atanh_lower(Fraction(1, 3)) + atanh_lower((x - 1) / (x + 1))


def certify_interval(a, b, coefficients, counts, depth=0):
    lower_a, lower_b = target_lower(a), target_lower(b)
    if all(
        DEGREE * value <= lower_a * (DEGREE - i) + lower_b * i
        for i, value in enumerate(coefficients)
    ):
        counts[depth] += 1
        return
    if depth >= 18:
        raise ArithmeticError(f"Unresolved interval [{a}, {b}]")
    left, right = bisect_bernstein(coefficients)
    midpoint = (a + b) / 2
    certify_interval(a, midpoint, left, counts, depth + 1)
    certify_interval(midpoint, b, right, counts, depth + 1)


def main():
    poly = power_coefficients()
    counts = Counter()
    for a, b in [(Fraction(0), Fraction(1)), (Fraction(1), Fraction(36))]:
        certify_interval(a, b, bernstein_coefficients(poly, a, b), counts)
    moments = [1] * (DEGREE + 1)  # One independent unit phase
    for _ in range(5):
        moments = [
            sum(comb(k, j)**2 * moments[j] for j in range(k + 1))
            for k in range(DEGREE + 1)
        ]
    expectation = sum(c * moment for c, moment in zip(poly, moments))
    x = Fraction(1, 3)
    upper_log_two = 2 * (atanh_lower(x) + x**17 / (17 * (1 - x*x)))
    if not expectation > Fraction(6949, 10000) > Fraction(694, 1000) > upper_log_two:
        raise ArithmeticError("Threshold comparison failed")
    print("Certified Bernstein intervals by depth:", sorted(counts.items()))
    print("Minorant expectation:", expectation)
    print("log(2) < 0.694 < 0.6949 < E[minorant]")


if __name__ == "__main__":
    main()
