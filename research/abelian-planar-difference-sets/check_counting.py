"""Finite arithmetic cross-checks for counting.md. No plane existence is assumed."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def v(x):
    return x * x + x + 1


def multiply(z, w):
    r, s = z
    t, u = w
    return r * t - s * u, r * u + s * t - s * u


def check_factorizations():
    roots = ((0, 1), (-1, -1))
    count = 0
    for r, s in product(range(-26, 27), repeat=2):
        h = r * r - r * s + s * s
        t = (isqrt(max(0, 4 * h - 3)) - 1) // 2
        if t < 2 or v(t) != h:
            continue
        g = gcd(h, 3)
        z = r, s
        for alpha, beta in product(roots, repeat=2):
            a = s
            b = -multiply(beta, z)[1]
            c = -multiply(alpha, z)[1]
            e = multiply(multiply(alpha, beta), z)[1]
            assert a and abs(b * c - a * e) == h
            assert b * c - a * e - g * a != 0
            count += 1
    return count


def check_triples():
    count = 0
    for c in range(2, 260):
        g = gcd(v(c), 3)
        s = (c + 1) % 3
        for d in range(1, isqrt(v(c) - g) + 1):
            if (v(c) - g) % d:
                continue
            a, b = c + d, c + (v(c) - g) // d
            if a % 3 != c % 3 or b % 3 != c % 3:
                continue
            t = a + b + 1
            n = v(c) // g * t - c - 1
            ra, rb, rc = (i + 1 - s for i in (a, b, c))
            w = n - a - b - c - 2 + 2 * s
            assert v(n) * g * g == v(a) * v(b) * v(c)
            assert ra * rb == rc * t
            assert gcd(ra * rb, ra * rc, rb * rc, w) == rc
            for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
                factor = v(i) * v(j) // (g * g)
                assert (2 * n + 1) ** 2 - factor * (2 * k + 1) ** 2 == 3 * (factor - 1)
            count += 1
    return count


if __name__ == "__main__":
    print(check_factorizations(), "signed factorizations")
    print(check_triples(), "arithmetic triples")
    theta = Fraction(2, 3)
    for expected in (Fraction(1, 2), Fraction(2, 5), Fraction(1, 3), Fraction(2, 7)):
        theta = 2 * theta / (2 + theta)
        assert theta == expected
    print("final exponent for at least two repeating axes", theta)
