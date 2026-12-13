"""Finite checks of the dyadic tail identities, using only exact fractions."""

from fractions import Fraction
from math import gcd, prod


def require(condition, *case):
    if not condition:
        raise ArithmeticError(case)


def check(c0, d0, length=7):
    c, d = [c0], [d0]
    b, r = [], []
    for _ in range(length):
        # Choose a positive next numerator even at a half-integer tie.
        b.append(1 + (2 * d[-1] + c[-1]) // (2 * c[-1]))
        c.append(b[-1] * c[-1] - d[-1])
        d.append(b[-1] * d[-1])
        r.append(Fraction(c[-1], c[-2]))

    separated = 0
    for n in range(length):
        g = gcd(c[n], d[n])
        u, v = c[n] // g, c[n + 1] // g
        require(gcd(u, v) == 1, c0, d0, n)
        w = 1
        for m in range(n + 1, length + 1):
            w = w * w * r[m - 1]
            k = 2 ** (m - n - 1)
            numerator = (c[m] // g) * prod(
                (c[j] // g) ** (2 ** (m - j - 1)) for j in range(n + 1, m)
            )
            require(w * u**k == numerator, c0, d0, n, m)
            if v > 1:
                require(numerator % v == 0 and w != 1, c0, d0, n, m)
                separated += 1

    for n in range(1, length):
        # Array index n represents denominator b_(n+1) in the paper.
        a, h = r[n - 1].as_integer_ratio()
        correction = r[n] - r[n - 1] / 4
        for p, q in ((1, 1), (3, 5), (8, 7)):
            x = q * (2 * h * b[n - 1] - a)
            delta = 4 * a * h * p * q
            e = 4 ** (2**n)
            gap = b[n] - Fraction(p, q) * e - correction
            require(x * x - delta * e == 4 * a * h * q**2 * gap, c0, d0, n, p, q)
    return separated


if __name__ == "__main__":
    counts = [check(c, d) for c in range(1, 21) for d in range(2 * c, 5 * c)]
    require(sum(counts) > 0)
    print(f"Checked {len(counts)} rational seeds and {sum(counts)} forced separations.")
