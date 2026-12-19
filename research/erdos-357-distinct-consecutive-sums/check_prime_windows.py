"""Exact finite checks for the arithmetic in prime-windows.md. Run without -O."""

from fractions import Fraction
from itertools import product
from math import floor, prod
from random import Random


def closest_crt(moduli, offsets, target):
    """Choose the representative nearest to target after rounding each offset."""
    value = 0
    period = 1
    for modulus, offset in zip(moduli, offsets, strict=True):
        residual = (round(offset) - value) * pow(period, -1, modulus)
        value += (residual % modulus) * period
        period *= modulus
    return value + period * round(Fraction(target - value, period))


def test_phases():
    # Section 2, including negative phases and both signs of the rounding error.
    count = 0
    primes = (2, 3, 5)
    for exponent in range(1, 5):
        moduli = tuple(p ** exponent for p in primes)
        for nums in product(range(-6, 7), repeat=3):
            phases = [Fraction(x, 8) for x in nums]
            t = closest_crt(moduli, [m * x for x, m in zip(phases, moduli)], 0)
            for phase, modulus in zip(phases, moduli):
                error = Fraction(t, modulus) - phase
                assert abs(error - round(error)) <= Fraction(1, 2 * modulus)
            count += 1
    return count


def test_collisions():
    # Construct actual duplicate sums, without storing the long list of marks.
    primes = (2, 3, 5, 7, 11, 13)
    period = prod(primes)
    samples = 0
    equal_pairs = 0
    distinct_starts = 0
    rng = Random(357)
    for k in range(1000):
        slope = 2 + Fraction(k, 1000)
        linear = Fraction(rng.randrange(1, 5000), 71)
        constant = Fraction(rng.randrange(-100, 101), 22)

        def mark(i):
            return floor(constant + linear * i + slope * i * i / 2)

        def term(i):
            return mark(i) - mark(i - 1)

        # The second difference of the real quadratic is in [2,3).
        # Flooring its three values changes it by strictly less than 2.
        size = 5 * period
        y = slope * 4 * period
        offsets = [p * linear + slope * p * (p - 2) / 2 for p in primes]
        t = closest_crt(primes, [b / slope for b in offsets], y / slope)
        assert abs(y - slope * t) <= slope * period / 2
        sums = []
        for p, offset in zip(primes, offsets):
            r = round(offset / slope)
            assert (t - r) % p == 0
            i = (t - r) // p
            assert 1 < i < i + p <= size
            values = [term(j) for j in range(i, i + p)]
            assert all(0 < a < b for a, b in zip(values, values[1:]))
            assert abs(sum(values) - (offset + slope * p * i)) < 1
            assert abs(sum(values) - slope * t) < 1 + slope / 2
            sums.append((sum(values), i, p))
        matches = [(i, j) for s, i, p in sums for z, j, q in sums if p < q and s == z]
        assert matches and len(set(s for s, _, _ in sums)) <= 5
        equal_pairs += len(matches)
        distinct_starts += sum(i != j for i, j in matches)
        samples += 1
    assert equal_pairs == distinct_starts
    return samples, equal_pairs


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    print("phase triples:", test_phases())
    print("rounded quadratics and equal pairs:", test_collisions())
