"""Finite checks for single-ray.md. Run with Python 3.12 and assertions enabled."""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm


def check_interpolation():
    bases = [F(10 + j, 10) for j in range(1, 4)] + [F(6, 5), F(33, 25)]
    for k, bound, limit in ((4, F(4, 3), 3), (7, F(6, 5), 2)):
        assert ((k + 1) * bound + bound ** (k + 1)) / k < limit
        for y, x in combinations_with_replacement(sorted(set(bases)), 2):
            v = sum(x ** (k - 1 - i) * y**i for i in range(k))
            assert v >= k * y ** (k - 1)
            # Test on a spanning pair, including the coincident-base case.
            for z in (x, y):
                assert z ** (k + 1) == (x + y**k / v) * z**k - (x * y) ** k / v


def prefix_witness(base, t, distinct):
    p, q = base.as_integer_ratio()
    modulus = lcm(*range(1, p))
    mask = (1 << modulus) - 1
    bits = 1
    previous = None
    for n in range(1, 251):
        t *= base
        a = int(t)
        if previous is not None:
            assert -q < q * a - p * previous < p
        if not distinct or previous != a:
            shift = a % modulus
            bits |= ((bits << shift) & mask) | (bits >> (modulus - shift))
        if bits == mask:
            return n
        previous = a
    raise AssertionError((base, t, distinct))


if __name__ == "__main__":
    check_interpolation()
    bases = (F(5, 4), F(6, 5), F(7, 6), F(9, 7), F(10, 9), F(11, 9), F(13, 10))
    multipliers = (F(1, 3), F(37, 5), F(117, 2), F(2**80))
    for base in bases:
        assert 1 < base and base**3 < base + 1
    lengths = [
        prefix_witness(base, t, distinct)
        for base in bases
        for t in multipliers
        for distinct in (True, False)
    ]
    print("Interpolation and strict bounds checked")
    print(f"{len(lengths)} residue certificates, longest prefix {max(lengths)}")
