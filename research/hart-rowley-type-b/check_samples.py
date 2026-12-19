"""Spot checks of the moment bounds by direct sums over class polynomials.

This program serves as a cross-check. It is not used to produce the
polynomial interpolation or to cover any part of the induction.
"""

import sys
from math import factorial

from flint import fmpz_poly

if not __debug__:
    raise RuntimeError("Assertions are required")


def direct(m, a, b):
    # Tabulate all required children without reversal. Only one layer
    # in a is needed, since the other two children have the same a.
    table = {(0, 0): fmpz_poly([1])}
    for i in range(a + 1):
        for j in range(b + 1):
            for k in range(m + 1):
                if not j and not k:
                    continue
                f = table[k, j] if i else fmpz_poly()
                if j:
                    f = f + table[k, j - 1].left_shift(2 * k + i)
                if k:
                    f = f + table[k - 1, j] * fmpz_poly([1] * (2 * (2 * k + i + j) - 2))
                table[k, j] = f
    return [int(x) for x in table[m, b].coeffs()]


def check(args, bounds):
    m, a, b = args
    coeff = direct(m, a, b)
    count = sum(coeff)
    assert count * factorial(m) * factorial(a) * factorial(b) == factorial(
        2 * m + a + b
    )
    mean, rem = divmod(sum(30 * k * c for k, c in enumerate(coeff)), count)
    assert rem == 0
    W, rem = divmod(sum((30 * k - mean) ** 2 * c for k, c in enumerate(coeff)), count)
    assert W > 0 and rem == 0
    # Sum the derivatives of exp((30k-mean)t - W t^2/2)
    # directly at every coefficient, without forming a branch mixture.
    H = [0] * 79
    for k, c in enumerate(coeff):
        y = 30 * k - mean
        v, w = c, c * y
        H[0] += v
        H[1] += w
        for r in range(2, 79):
            v, w = w, y * w - (r - 1) * W * v
            H[r] += w
    assert H[:3] == [count, 0, 0]
    p = min(48, m + min(a, b))
    for r in range(3, 79):
        lhs = H[r] * 10**24 * 4**r
        rhs = bounds[p, r] * count * factorial(r)
        assert lhs**2 <= rhs**2 * W**r, (args, r)


def main(path):
    with open(path) as f:
        bounds = {(p, r): u for p, r, u in (map(int, s.split()) for s in f)}
    samples = [
        (0, 14, 14),
        (0, 89, 16),
        (1, 20, 13),
        (2, 13, 28),
        (6, 9, 9),
        (6, 28, 9),
        (10, 21, 4),
        (13, 1, 23),
        (15, 0, 0),
        (15, 50, 0),
        (24, 7, 7),
        (28, 3, 4),
        (46, 2, 1),
        (47, 1, 1),
        (0, 48, 48),
        (1, 50, 47),
        (48, 0, 0),
        (52, 16, 0),
    ]
    for args in samples:
        check(args, bounds)
    print(len(samples), "profile sums verified through order 78")


if __name__ == "__main__":
    main(sys.argv[1])
