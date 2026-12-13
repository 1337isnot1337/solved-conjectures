"""Small exact checks of the offset construction and the cyclic Fourier argument."""

from fractions import Fraction as F
from itertools import product
from math import gcd


def signed_sums(a):
    for coeff in product((-1, 0, 1), repeat=len(a)):
        if any(coeff):
            yield sum(coeff), sum(x * y for x, y in zip(coeff, a))


def template(labels, q):
    assert all(s or z % q for s, z in signed_sums(labels))
    t = (len(labels) - 1).bit_length()
    m = t + 1
    modulus = m * q
    offsets = [m * c + 1 for c in labels] + [modulus << j for j in range(t)]
    bound = modulus << (t + 1)
    assert sum(offsets) < bound
    assert all(s or z for s, z in signed_sums(offsets))
    return offsets, bound


def check_offsets():
    for labels, q in [([0, 1], 2), ([0, 1, 2], 3), ([0, 1, 2, 4], 7)]:
        offsets, bound = template(labels, q)
        for step in [5, 8]:
            # Two residues, the small template, and two remaining vectors.
            d = [1, 2] + [step * v for v in offsets] + [step * bound, 2 * step * bound]
            pivot = sum(d) + 1
            a = [pivot + v for v in d]
            assert all(z for s, z in signed_sums(a))


def check_frequencies():
    cases = 0
    for n in (25, 32, 36, 45, 61):
        for scale in (1, 2, 4):
            for h in (1, 2, 3, 4):
                residues = [a for a in range(n) if n // gcd(scale * a, n) > 2 * h * h]
                for a, b in product(residues, repeat=2):
                    pairs = [(i, j) for i in range(-h, h + 1) for j in range(-h, h + 1)
                             if (i or j) and scale * (a * i + b * j) % n == 0]
                    if pairs:
                        i, j = min(pairs, key=lambda u: max(map(abs, u)))
                        assert i and j
                        assert all(i * v == j * u for u, v in pairs)
                        assert len(pairs) <= 2 * (h // max(abs(i), abs(j)))
                    cases += 1
    return cases


if __name__ == "__main__":
    assert F(1, 3) - F(1, 32) > F(2, 8)
    assert F(3, 32) - F(1, 8) == -F(1, 32)
    check_offsets()
    print(f"Checked six combined offset sets and {check_frequencies()} frequency cases.")
