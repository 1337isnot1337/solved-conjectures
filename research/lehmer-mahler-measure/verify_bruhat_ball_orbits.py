#!/usr/bin/env python3
"""Check the finite ball orbital sums and fourth moment used in BR5."""

from collections import Counter
from itertools import product


def ball_histogram(prime, depth, radius, eta, xi):
    """Count the two residue variables by their resulting character exponent."""
    modulus = prime**depth
    target = pow(prime, 2 * radius, modulus)
    counts = [0] * modulus
    for u, v in product(range(modulus), repeat=2):
        if u * v % modulus == target:
            counts[(eta * u + xi * v) % modulus] += 1
    if sum(counts) > (depth + 1) * modulus:
        raise AssertionError("absolute ball count exceeds BR6")
    return counts


def verify_character_identity(counts, expected, prime):
    """Test equality in Q(zeta_{p^m}) by the prime-power cyclotomic relation."""
    if len(counts) == 1:
        if counts != expected:
            raise AssertionError("trivial character")
        return
    stride = len(counts) // prime
    for base in range(stride):
        residues = range(base, len(counts), stride)
        if len({counts[i] - expected[i] for i in residues}) != 1:
            raise AssertionError("primitive character sum differs")


def verify_balls():
    number = 0
    for prime, max_depth in ((3, 4), (5, 3), (7, 3), (11, 2)):
        for depth, radius in product(range(max_depth + 1), range(5)):
            modulus = prime**depth
            for eta, xi in ((1, 1), (1, 2), (2, prime - 1)):
                counts = ball_histogram(prime, depth, radius, eta, xi)
                expected = [0] * modulus
                if depth == 0:
                    expected[0] = 1
                elif radius == 0:
                    for u in range(modulus):
                        if u % prime:
                            exponent = eta * u + xi * pow(u, -1, modulus)
                            expected[exponent % modulus] += 1
                elif depth == 1:
                    expected[0] = -1
                verify_character_identity(counts, expected, prime)
                number += 1
    return number


def verify_fourth_moments():
    for prime in (3, 5, 7, 11, 13, 17, 19, 23):
        histogram = Counter(
            ((x + y) % prime, (pow(x, -1, prime) + pow(y, -1, prime)) % prime)
            for x, y in product(range(1, prime), repeat=2)
        )
        energy = sum(n * n for n in histogram.values())
        if energy > 3 * prime**2 or any(
            n > 2 for pair, n in histogram.items() if pair != (0, 0)
        ):
            raise AssertionError(f"inverse-graph fourth moment at {prime}")


if __name__ == "__main__":
    fixtures = verify_balls()
    verify_fourth_moments()
    print(f"{fixtures} exact prime-power ball sums and 8 fourth-moment counts passed.")
