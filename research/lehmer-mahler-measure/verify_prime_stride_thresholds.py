"""Finite checks of the golden and plastic boundary formulas, using integers."""

from collections import Counter
from fractions import Fraction
from itertools import product


def multiply_by_root(vector, polynomial):
    """Multiply by T in the integral power basis of a monic polynomial."""
    highest = vector[-1]
    shifted = (0,) + vector[:-1]
    return tuple(a - highest * b for a, b in zip(shifted, polynomial[:-1]))


def power_vectors(polynomial, width):
    power = (1,) + (0,) * (len(polynomial) - 2)
    vectors = []
    for _ in range(width):
        vectors.append(power)
        power = multiply_by_root(power, polynomial)
    return vectors


def count_binary_words(vectors):
    counts = Counter({(0,) * len(vectors[0]): 1})
    for vector in vectors:
        translated = Counter({
            tuple(a + b for a, b in zip(point, vector)): count
            for point, count in counts.items()
        })
        counts.update(translated)
    return counts


def states_at_stride(polynomial, q, n):
    inflated = [0] * (q * (len(polynomial) - 1) + 1)
    inflated[::q] = polynomial
    first = power_vectors(inflated, n)
    second = power_vectors(polynomial, n)
    return first, [a + b for a, b in zip(first, second)]


def golden_weights(terms):
    states = (Fraction(1), Fraction(0), Fraction(0))
    weights = [states[0]]
    s = Fraction(1, 8)
    for _ in range(terms):
        zero, unit, inverse = states
        states = zero + s * inverse, 2 * s * zero + inverse, s * unit
        weights.append(states[0])
    return weights


def enumerate_signed_weight(n):
    weight = Fraction()
    for digits in product((-1, 0, 1), repeat=n):
        a, b = 0, 0
        for digit in digits:
            a, b = b + digit, a + b
        if a == b == 0:
            weight += Fraction(1, 8 ** sum(d != 0 for d in digits))
    return weight


def main():
    weights = golden_weights(9)
    assert weights == [enumerate_signed_weight(n) for n in range(10)]
    assert weights[:4] == [1, 1, 1, Fraction(257, 256)]
    for polynomial in ((-1, -1, 1), (-1, 1, 1)):
        for q, n in ((3, 7), (3, 9), (5, 13), (5, 15)):
            first, joint = states_at_stride(polynomial, q, n)
            r = max(0, n - 2 * q)
            assert len(count_binary_words(first)) == 2**n * Fraction(7, 8)**r
            counts = count_binary_words(joint)
            assert sum(c*c for c in counts.values()) == 2**n * weights[r]
    for q, n in ((3, 8), (3, 11), (3, 12), (5, 16)):
        first, _ = states_at_stride((-1, -1, 0, 1), q, n)
        r = max(0, n - 3 * q)
        assert len(count_binary_words(first)) == 2**n * Fraction(7, 8)**r
    t = Fraction(203, 1000)
    assert 2**1444 * t**625 > 1
    assert (1 + 2*(t + t**4 / (1 - t**5)))**2 < 2
    print("Golden collision weights, both ordinary lane counts, and Gaussian cutoff passed.")


if __name__ == "__main__":
    main()
