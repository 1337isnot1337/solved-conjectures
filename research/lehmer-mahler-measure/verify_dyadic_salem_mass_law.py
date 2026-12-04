"""Exact finite checks for the signed dyadic determinant and its prime congruences."""

from collections import Counter
from fractions import Fraction
from math import gcd, lcm


def signed_orbits(order):
    """Pair a root with its inverse, deleting orders one and three."""
    remaining = set(range(order)) - {0, order // 3, 2 * order // 3}
    counts = Counter()
    while remaining:
        start = min(remaining)
        root = start
        length = 0
        while True:
            remaining.remove(root)
            remaining.remove(-root % order)
            length += 1
            root = 2 * root % order
            if root in (start, -start % order):
                break
        counts[length, 1 if root == start else -1] += 1
    return counts


def signed_trace(order, power):
    double = 2**power
    difference = gcd(order, double - 1) - gcd(order, double + 1)
    assert difference % 2 == 0
    return difference // 2 - (-1)**power


def check_determinant(order):
    cycles = signed_orbits(order)
    dimension = (order - 3) // 2
    assert sum(f * count for (f, _), count in cycles.items()) == dimension
    traces = [0] + [signed_trace(order, j) for j in range(1, dimension + 1)]
    for j, trace in enumerate(traces[1:], start=1):
        from_cycles = sum(count * f * sign**(j // f)
                          for (f, sign), count in cycles.items() if j % f == 0)
        assert from_cycles == trace

    # Newton identities build det(1-xF) from independent gcd counts.
    coefficients = [1]
    for j in range(1, dimension + 1):
        total = -sum(traces[i] * coefficients[j - i] for i in range(1, j + 1))
        coefficient, remainder = divmod(total, j)
        assert remainder == 0
        coefficients.append(coefficient)

    def evaluate(x):
        value = 0
        for coefficient in reversed(coefficients):
            value = coefficient + x * value
        return value

    signed_factor = Fraction(1)
    for (degree, sign), count in cycles.items():
        x = Fraction(1, 2**degree)
        signed_factor *= (1 + sign * x + x*x)**count
    assert evaluate(Fraction(1, 8)) / evaluate(Fraction(1, 2)) == signed_factor
    print(f"N={order}: {dimension} exact traces and the rational determinant ratio passed")


def phi(number):
    return sum(gcd(residue, number) == 1 for residue in range(1, number + 1))


def check_congruences():
    modulus = 420
    units = phi(modulus)
    for b in (1, 3, 5, 7, 9, 13, 21, 25, 33, 49, 55, 63, 77, 91, 105, 121, 143):
        common = lcm(modulus, b)
        permitted = [x for x in range(311, common, modulus) if gcd(x, common) == 1]
        direct = Fraction(sum(gcd(x + 4, b) for x in permitted), len(permitted))
        expected = sum(Fraction(phi(a) * units, phi(lcm(modulus, a)))
                       for a in range(1, b + 1)
                       if b % a == 0 and 315 % gcd(a, modulus) == 0)
        assert direct == expected
    print("17 exact primitive-residue averages passed")


def check_seed_changes():
    base = 315
    for f in range(1, 22, 2):
        base *= (2**f + 1)**2
    for j in range(1, 111):
        bound = 315 if j % 2 else 315 * (2**(j // 2) + 1)
        assert gcd(base, 2**j - 1) <= bound
    for prime in (11, 13, 17, 19, 23, 29, 31):
        enlarged = base * (2**prime - 1)
        assert signed_trace(enlarged, prime) > signed_trace(base, prime)
        for j in range(1, 111):
            change = signed_trace(enlarged, j) - signed_trace(base, j)
            assert change >= 0
            if j % prime:
                assert change == 0
            assert gcd(enlarged, 2**j + 1) == gcd(base, 2**j + 1)
        base = enlarged
    print("Negative-seed bounds and seven monotone prime-index extensions passed")


def check_power_exclusions():
    # Include a base-two Wieferich prime, where the first necessary exponent is two.
    for prime in (3, 5, 7, 11, 13, 17, 1093):
        order = next(j for j in range(1, prime) if pow(2, j, prime) == 1)
        value = 2**order - 1
        valuation = 0
        while value % prime == 0:
            valuation += 1
            value //= prime
        exponent = max(valuation, 2 if prime == 3 else 1)
        residue_degree = order * prime**(exponent - valuation)
        assert pow(2, residue_degree, prime**exponent) == 1
        assert pow(2, residue_degree, prime**(exponent + 1)) != 1
        assert prime**exponent not in (1, 3)
        if prime == 1093:
            assert valuation == 2
    print("Seven residue power exclusions passed, including the Wieferich prime 1093")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for test_order in (105, 315, 1155):
        check_determinant(test_order)
    check_congruences()
    check_seed_changes()
    check_power_exclusions()
