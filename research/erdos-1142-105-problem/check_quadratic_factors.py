"""Exhaust the rational traces bounded in off-center-quadratics.md."""

from fractions import Fraction
from functools import cache
from math import gcd, isqrt


@cache
def trace_polynomial(index, trace):
    previous, current = 2, trace
    for _ in range(1, index):
        previous, current = current, trace * current - previous
    return (current - 2) / (trace - 2)


def power_of_two(value):
    return value > 0 and value & (value - 1) == 0


def unit_valuation(value):
    numerator, denominator = abs(value).as_integer_ratio()
    if power_of_two(numerator) and power_of_two(denominator):
        return numerator.bit_length() - denominator.bit_length()
    return None


def rational_square_root(value):
    if value < 0:
        return None
    numerator, denominator = value.as_integer_ratio()
    top, bottom = isqrt(numerator), isqrt(denominator)
    if top * top == numerator and bottom * bottom == denominator:
        return Fraction(top, bottom)
    return None


def power_remainder(exponent, root_sum, root_product):
    """Return the coefficients of X^exponent modulo X² - root_sum X + root_product."""
    linear, constant = 0, 1
    for _ in range(exponent):
        linear, constant = root_sum * linear + constant, -root_product * linear
    return linear, constant


def possible_traces(j, m):
    smaller = min(j, m)
    integer_bound = 4 if smaller == 1 else 3
    for absolute_value in range(3, integer_bound + 1):
        yield Fraction(absolute_value)
        yield Fraction(-absolute_value)
    denominator = 2
    while (denominator <= 256 if smaller == 1
           else denominator ** (smaller - 1) <= (j + m) ** 2):
        for numerator in range(1 - 2 * denominator, 2 * denominator, 2):
            yield Fraction(numerator, denominator)
        denominator *= 2


def factors(j, m, trace):
    r = j + m
    first = trace_polynomial(j, trace)
    second = trace_polynomial(m, trace)
    v_first, v_second = unit_valuation(first), unit_valuation(second)
    if v_first is None or v_second is None or (v_first - v_second) % r:
        return
    magnitude = Fraction(2) ** ((v_first - v_second) // r)
    for root_product in (magnitude, -magnitude):
        if root_product ** r != first / second:
            continue
        absolute_sum = rational_square_root(root_product * (trace + 2))
        if absolute_sum is None:
            continue
        for root_sum in (absolute_sum, -absolute_sum):
            if rational_square_root(root_sum ** 2 - 4 * root_product) is not None:
                continue
            linear_r, constant_r = power_remainder(r, root_sum, root_product)
            linear_j, constant_j = power_remainder(j, root_sum, root_product)
            # A zero linear coefficient would give (alpha/beta)^j = 1.
            assert linear_j
            coefficient = linear_r / linear_j
            if (coefficient > 0 and power_of_two(coefficient.denominator)
                    and constant_r - 1 == coefficient * constant_j):
                yield r, j, coefficient, root_sum, root_product


def main():
    answers = []
    tested = 0
    for j in range(1, 31):
        for m in range(1, 31):
            if gcd(j, m) != 1 or j == m or (min(j, m) == 1 and max(j, m) <= 3):
                continue
            for trace in possible_traces(j, m):
                tested += 1
                answers.extend(factors(j, m, trace))
    print(f"{tested} ordered exponent and trace triples checked")
    for r, j, coefficient, root_sum, root_product in answers:
        print(f"r={r}, j={j}, T={coefficient}, c={root_sum}, W={root_product}")
    assert answers == [(5, 1, Fraction(11, 4), 1, Fraction(-1, 2))]


if __name__ == "__main__":
    main()
