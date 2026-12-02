"""Test the finite modular lower bound for every mask at small moduli."""
from fractions import Fraction
from itertools import product
from math import gcd, prod


def check_modulus(q):
    counts = [0] * (1 << q)
    for u, v in product(range(q), repeat=2):
        if gcd(gcd(u, v), q) != 1:
            continue
        for g, h in product(range(q), repeat=2):
            roots = (v*h + g*u, u*h - g*v, v*h - g*u, u*h + g*v)
            used = 0
            for root in roots:
                used |= 1 << (root % q)
            counts[used] += 1
    for r in range(q):
        bit = 1 << r
        for mask in range(1 << q):
            if mask & bit:
                counts[mask] += counts[mask ^ bit]

    primes = [p for p in range(3, q + 1, 2)
              if q % p == 0 and all(p % d for d in range(2, p))]
    constant = prod(1 - Fraction(4, (p + 1)**2) for p in primes)
    parities = [sum(1 << r for r in range(i, q, 2)) for i in range(2)]
    for mask, count in enumerate(counts):
        size = mask.bit_count()
        if q % 2 == 0:
            size = max((mask & parity).bit_count() for parity in parities)
        bound = constant * size**4 / (2 if q % 2 == 0 else 1)
        if count < bound:
            raise AssertionError((q, mask, count, bound))
    return len(counts)


if __name__ == '__main__':
    moduli = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16]
    masks = sum(check_modulus(q) for q in moduli)
    print(f'Modular bound holds for all {masks:,} masks over {len(moduli)} moduli.')
