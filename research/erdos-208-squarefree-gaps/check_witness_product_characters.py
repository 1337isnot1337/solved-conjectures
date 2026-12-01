"""Check the finite identities used in witness-product-characters.md."""

from collections import Counter
from itertools import product
from math import comb, factorial, prod


def unit_logarithms(prime: int) -> dict[int, int]:
    modulus = prime**2
    order = prime * (prime - 1)
    for generator in range(2, modulus):
        logs = {pow(generator, j, modulus): j for j in range(order)}
        if len(logs) == order and 0 not in logs and all(x % prime for x in logs):
            return logs
    raise AssertionError("missing primitive root")


def check_local_character_identity() -> int:
    checked = 0
    for prime in (5, 7, 11, 13):
        modulus = prime**2
        logs = unit_logarithms(prime)
        order = len(logs)
        for scalar in (1, 2, 3, modulus - 1):
            for bins in (3, 7, 12):
                for bucket in range(bins):
                    allowed = [
                        y for y in logs if y * bins // modulus == bucket
                    ]
                    roots = [
                        x for x in logs
                        if (scalar * pow(x, -2, modulus) % modulus) in allowed
                    ]
                    for character in range(order):
                        direct = Counter((-character * logs[x]) % order for x in roots)
                        if character % 2:
                            assert all(
                                direct[j] == direct[j + order // 2]
                                for j in range(order // 2)
                            )
                        else:
                            square_root = -character // 2 % order
                            assert -2 * square_root % order == character
                            if character:
                                assert square_root not in (0, order // 2)
                            expanded = Counter()
                            for y in allowed:
                                relative_log = logs[y] - logs[scalar]
                                exponent = -square_root * relative_log % order
                                expanded[exponent] += 1 + (-1 if relative_log % 2 else 1)
                            assert direct == +expanded
                        checked += 1
    return checked


def check_collision_bound() -> int:
    checked = 0
    candidates = (17, 19, 23, 29, 31)
    for rows in ((5,), (7,), (13,), (5, 7), (5, 11), (11, 13)):
        tuple_size = 2 * len(rows)
        modulus = prod(prime**2 for prime in rows)
        cap = max(candidates)**tuple_size
        counts = Counter(
            prod(values) % modulus for values in product(candidates, repeat=tuple_size)
        )
        assert all(
            count <= factorial(tuple_size) * (cap // modulus + 1)
            for count in counts.values()
        )
        collisions = sum(count**2 for count in counts.values())
        assert (
            modulus * collisions
            <= 2 * cap * factorial(tuple_size) * len(candidates)**tuple_size
        )
        checked += 1
    return checked


def check_distinct_sample_amplification() -> int:
    checked = 0
    for population in (400, 800, 2000):
        for positives in (population // 2, 9 * population // 16, 5 * population // 8):
            negatives = population - positives
            for sample in (3, 7, 15, 30):
                coefficient = sum(
                    (-1)**j * comb(negatives, j) * comb(positives, sample - j)
                    for j in range(sample + 1)
                )
                scaled_maximum = max(
                    abs(positives - negatives) ** (2 * sample),
                    (sample * population) ** sample,
                )
                assert (
                    coefficient**2 * population ** (2 * sample)
                    <= 16 ** (2 * sample) * comb(population, sample)**2 * scaled_maximum
                )
                checked += 1
    return checked


if __name__ == "__main__":
    print(f"{check_local_character_identity():,} exact character-coefficient checks passed")
    print(f"{check_collision_bound()} product collision counts passed")
    print(f"{check_distinct_sample_amplification()} distinct-subset sampling checks passed")
