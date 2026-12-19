"""Check the finite inputs for the random subset-sum threshold at Lehmer's number."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt

MODULUS = 65521
MAX_EXPONENT = 2048
LEHMER = (1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1)


def check_four_columns():
    """Test every support 0 < a < b < c together with the constant column."""
    assert all(MODULUS % d for d in range(2, isqrt(MODULUS) + 1))
    degree = len(LEHMER) - 1
    power = [1] + [0] * (degree - 1)
    columns = []
    for _ in range(MAX_EXPONENT + 1):
        columns.append(power[1:])  # Project away the constant coordinate.
        shifted = [0] + power[:-1]
        power = [(entry - power[-1] * coeff) % MODULUS
                 for entry, coeff in zip(shifted, LEHMER[:-1])]

    for a in range(1, MAX_EXPONENT - 1):
        column = columns[a]
        pivot = next(i for i, entry in enumerate(column) if entry)
        scale = pow(column[pivot], -1, MODULUS)
        normalized = [entry * scale % MODULUS for entry in column]
        seen = set()
        for b in range(a + 1, MAX_EXPONENT + 1):
            # In the further quotient by column a, two later columns must
            # never determine the same projective point.
            column_b = columns[b]
            projected = [(value - column_b[pivot] * normalized[i]) % MODULUS
                         for i, value in enumerate(column_b) if i != pivot]
            first_nonzero = next((entry for entry in projected if entry), None)
            assert first_nonzero is not None, (a, b)
            scale = pow(first_nonzero, -1, MODULUS)
            point = tuple(entry * scale % MODULUS for entry in projected)
            assert point not in seen, (a, b)
            seen.add(point)


def check_five_site_identity():
    product = [0] * (len(LEHMER) + 2)
    for i, coeff in enumerate(LEHMER):
        for j, multiplier in enumerate((1, -1, 1)):
            product[i + j] += coeff * multiplier
    assert {i: c for i, c in enumerate(product) if c} == {
        0: 1, 5: -1, 6: -1, 7: -1, 12: 1,
    }


def check_five_site_counts():
    lower = Fraction(1176, 1000)
    assert lower**9 > 4 and (lower - 1) * lower**18 > 3
    degree = len(LEHMER) - 1
    power = [1] + [0] * (degree - 1)
    powers = []
    for _ in range(51):  # Four successive gaps are at most 8, 17, 17, 8.
        powers.append(power)
        power = [x - power[-1] * coeff
                 for x, coeff in zip([0] + power[:-1], LEHMER[:-1])]

    signs = list(product((-1, 1), repeat=2))
    suffixes = defaultdict(list)
    for c in range(1, 50):
        for d in range(c + 1, min(c + 9, 51)):
            for sc, sd in signs:
                value = tuple(sc*x + sd*y for x, y in zip(powers[c], powers[d]))
                suffixes[value].append((c, d, sc, sd))

    supports = set()
    for a in range(1, 9):
        for b in range(a + 1, a + 18):
            for sa, sb in signs:
                target = tuple(-one - sa*x - sb*y
                               for one, x, y in zip(powers[0], powers[a], powers[b]))
                for c, d, sc, sd in suffixes.get(target, ()):
                    if b < c <= b + 17:
                        assert (sa, sb, sc, sd) == (-1, -1, -1, 1)
                        supports.add((0, a, b, c, d))
    assert Counter(sites[-1] for sites in supports) == {12: 1, 14: 1, 15: 2, 19: 2}
    counts = [sum(length - sites[-1] for sites in supports)
              for length in (MAX_EXPONENT, MAX_EXPONENT + 1)]
    assert counts == [12194, 12200]
    assert Fraction(sum(counts), 2*MAX_EXPONENT + 1) == Fraction(24394, 4097)


def check_growth_bound():
    lower = Fraction(1176, 1000)
    upper = Fraction(11763, 10000)
    assert sum(c * lower**i for i, c in enumerate(LEHMER)) < 0
    assert sum(c * upper**i for i, c in enumerate(LEHMER)) > 0
    assert 1 + lower / (lower - 1)**2 < 40
    for length in (MAX_EXPONENT, MAX_EXPONENT + 1):
        # Compare (40 m^8 beta^m)^25 with 2^(7m) by cross multiplication.
        assert ((40 * length**8)**25 * upper.numerator**(25 * length)
                < 2**(7 * length) * upper.denominator**(25 * length))


if __name__ == '__main__':
    check_four_columns()
    check_five_site_identity()
    check_five_site_counts()
    check_growth_bound()
    print(f'Every four powers through exponent {MAX_EXPONENT} are independent.')
    print('Six normalized signed five-site patterns give the intensity 24394/4097.')
    print('Both single-lane support exponents are strictly below 7/25.')
