"""Exact arithmetic checks for the localized modular determinant argument."""

from fractions import Fraction
from math import gcd
from random import Random


def determinant(rows):
    rows = [row[:] for row in rows]
    previous = 1
    sign = 1
    for i in range(len(rows) - 1):
        pivot_row = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot_row is None:
            return 0
        if pivot_row != i:
            rows[i], rows[pivot_row] = rows[pivot_row], rows[i]
            sign = -sign
        pivot = rows[i][i]
        for j in range(i + 1, len(rows)):
            for k in range(i + 1, len(rows)):
                numerator = rows[j][k] * pivot - rows[j][i] * rows[i][k]
                rows[j][k], remainder = divmod(numerator, previous)
                assert remainder == 0
            rows[j][i] = 0
        previous = pivot
    return sign * rows[-1][-1]


def main():
    rng = Random(208)
    nonzero = 0
    for degree in (2, 3, 5, 9, 15):
        for _ in range(32):
            p, q = rng.sample((7, 11, 13, 17, 19, 23), 2)
            modulus = (p*q)**2
            start = rng.randrange(100)
            target = rng.choice([b for b in range(1, 60) if gcd(b, modulus) == 1])
            eligible = [x for x in range(70) if gcd(start+x, modulus) == 1]
            rows = []
            for x in rng.sample(eligible, 2*degree):
                v = target * pow(start+x, -2, modulus) % modulus
                v += modulus * rng.randrange(4)
                powers = [x**j for j in range(degree+1)]
                rows.append(powers[:-2] + [v*t for t in powers])
            value = determinant(rows)
            assert value % modulus**(degree-1) == 0
            nonzero += int(value != 0)

    assert nonzero
    for i in range(1, 1001):
        a = Fraction(2, 5) + (Fraction(286, 709) - Fraction(2, 5)) * Fraction(i, 1001)
        b = 1-a
        margin = b - (3*a/2 - (38*a-14)/157)
        eta = margin/4
        assert margin > 0
        for sigma in (2*b/3, a):
            for gamma in (b/3, a/2):
                width = (24*sigma + 28*gamma - 14)/157 - eta
                assert 0 < width < b/3
                assert 157*width + 14*(1-2*gamma) < 12*(2*sigma)
                assert sigma + gamma - width < b
    print(f"160 exact determinant checks ({nonzero} nonzero) and 4,000 exponent checks passed")


if __name__ == "__main__":
    main()
