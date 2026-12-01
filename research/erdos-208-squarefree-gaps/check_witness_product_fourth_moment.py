"""Check finite lattice and ratio identities from witness-product-fourth-moment.md."""

from collections import Counter
from math import isqrt


def shortest_squares(prime: int) -> dict[int, int]:
    modulus = prime**2
    maximum = 2 * modulus
    radius = isqrt(maximum)
    lengths = {}
    for y in range(-radius, radius + 1):
        for x in range(-radius, radius + 1):
            length = x**2 + y**2
            if length == 0 or length > maximum:
                continue
            if y % prime:
                multipliers = (x * pow(y, -1, modulus) % modulus,)
            elif x % prime or y == 0:
                continue
            else:
                reduced = (x // prime) * pow(y // prime, -1, prime) % prime
                multipliers = range(reduced, modulus, prime)
            for multiplier in multipliers:
                if multiplier % prime:
                    lengths[multiplier] = min(lengths.get(multiplier, maximum), length)
    assert len(lengths) == prime * (prime - 1)
    return lengths


def check_intervals() -> tuple[int, int]:
    intervals_checked = vectors_checked = 0
    for p in (5, 7, 11, 19, 31):
        modulus = p**2
        lengths = shortest_squares(p)
        order = len(lengths)
        for radius in range(1, isqrt(2 * modulus) + 1):
            count = sum(length <= radius**2 for length in lengths.values())
            assert count <= 16 * radius**2
            vectors_checked += 1
        for width in (1, p // 2, p - 1, p, 2 * p, min(p * p - 1, 4 * p + 1)):
            for start in (-width // 3, 0, 13, modulus - width // 2):
                units = [x % modulus for x in range(start, start + width) if x % p]
                inverses = [pow(x, -1, modulus) for x in units]
                ratios = Counter(x * y % modulus for x in units for y in inverses)
                products = Counter(x * y % modulus for x in units for y in units)
                assert sum(ratios.values()) == len(units)**2
                energy = sum(count**2 for count in ratios.values())
                assert energy == sum(count**2 for count in products.values())
                if width <= p:
                    assert energy <= 32 * width**2 * p.bit_length()
                scaled_variance = sum(
                    (order * ratios[multiplier] - len(units)**2)**2
                    for multiplier in lengths
                )
                assert scaled_variance == order * (order * energy - len(units)**4)
                for multiplier, length in lengths.items():
                    difference = order * ratios[multiplier] - len(units)**2
                    assert difference**2 * length <= 32 * order**2 * (width**2 + length)
                intervals_checked += 1
    return intervals_checked, vectors_checked


if __name__ == "__main__":
    intervals, vectors = check_intervals()
    print(f"{intervals} exact interval-energy checks and {vectors} lattice bounds passed")
