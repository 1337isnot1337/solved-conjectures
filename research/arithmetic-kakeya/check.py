"""Exact finite checks of the entropy inequalities. Run with Python 3.12+."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import Random


def weight(values):
    """exp(-N H) times N^N, for a uniform sample of N rows."""
    return prod(c**c for c in Counter(values).values())


def test(starts, length, factors):
    n = len(starts)
    steps = range(1, n + 1)
    m = 1
    layers = [[a + j * d for d, a in zip(steps, starts)] for j in range(length)]
    combined = Fraction(1)
    for q in factors:
        parents = [(d % m, a % m) for d, a in zip(steps, starts)]
        width = q * m
        step_digit = [d % width for d in steps]
        given = Fraction(weight(parents), weight(zip(parents, step_digit)))
        cost = Fraction(sum(gcd(h, q) for h in range(q)), q)
        if length % q:
            cost += Fraction(q - 1, length)
        projected = prod(Fraction(weight(parents), weight(zip(parents, (x % width for x in layer))))
                         for layer in layers)
        if projected < (given / cost**n) ** length:
            raise AssertionError((starts, length, m, q))
        combined *= given / cost**n
        m = width
    if m < n or prod(len(set(layer)) for layer in layers)**n < combined**length:
        raise AssertionError((starts, length, factors))

    # Use a power of two for the real normalization, including at powers of two.
    scale = 1 << n.bit_length()
    m = 1
    while m < scale:
        q = min(scale // m, 1 << (length.bit_length() - 1))
        parents = [(m * d // scale, (m * a // (length * scale)) % m)
                   for d, a in zip(steps, starts)]
        width = m * q
        given = Fraction(weight(parents), weight(zip(parents, (width * d // scale for d in steps))))
        # A rational majorant from the unsimplified harmonic sum in the proof.
        cost = 3 + Fraction(q, length) + 4 * sum(Fraction(1, h) for h in range(1, q - 1))
        projected = Fraction(1)
        for layer in layers:
            bins = [width * (x - (a // (length * scale)) * length * scale) // (length * scale)
                    for x, a in zip(layer, starts)]
            projected *= Fraction(weight(parents), weight(zip(parents, bins)))
        if projected < (given / cost**n) ** length:
            raise AssertionError((starts, length, m, q, "leading"))
        m = width


if __name__ == "__main__":
    count = 0
    for starts in product(range(-3, 4), repeat=4):
        for length, factors in [(2, (2, 2)), (3, (2, 3)), (4, (4,))]:
            test(starts, length, factors)
            count += 1
    rng = Random(1381)
    for factors in [(2, 3, 2), (5, 5), (6, 8), (7, 5, 2)]:
        for length in (2, 5, 7, 12, 16, 24):
            for _ in range(8):
                n = rng.randint(prod(factors) // 2, prod(factors))
                starts = [rng.randrange(-n**2, n**2) for _ in range(n)]
                test(starts, length, factors)
                count += 1
    print(f"{count} checks passed")
