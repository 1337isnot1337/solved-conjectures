"""Exact checks of polynomial identities in the Balan–Jiang bounds."""

from fractions import Fraction
from itertools import zip_longest
from math import comb


def add(p, q):
    return [a + b for a, b in zip_longest(p, q, fillvalue=0)]


def scale(c, p):
    return [c * a for a in p]


def multiply(p, q):
    product = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            product[i + j] += a * b
    return product


def test_upper(limit):
    # Coefficients of pi times the approximant are rational.
    terms = [[1], [-1, 2]]
    polynomial = [2]
    remaining = 2
    for j in range(1, limit + 1):
        if j >= 2:
            terms.append(add(multiply([-2, 4], terms[-1]), scale(-1, terms[-2])))
        c = Fraction(4 * (-1) ** (j - 1), 4 * j * j - 1)
        polynomial = add(polynomial, scale(c, terms[j]))
        remaining -= abs(c)
        if remaining != Fraction(2, 2 * j + 1) or sum(map(abs, polynomial)) > 4 * 7**j:
            raise ArithmeticError(("upper", j))


def integral(p):
    # Odd moments vanish. The even moments are Catalan numbers.
    return sum(c * (comb(2 * i, i) // (i + 1)) for i, c in enumerate(p[::2]))


def test_lower(limit):
    q = [[1], [0, 1]]
    while len(q) <= 2 * limit - 2:
        q.append(add([0] + q[-1], scale(-1, q[-2])))
    for b in (4, 7, 20):
        xi = -b - 2
        values = [sum(a * xi**j for j, a in enumerate(p)) for p in q]
        f = [1]
        for m in range(2, limit + 1):
            for degree in (2 * m - 3, 2 * m - 2):
                f = add(f, scale(values[degree], q[degree]))
            h = add(f, [Fraction(1, b)])
            if integral(multiply([b, 1], h)) != -1:
                raise ArithmeticError(("trace", b, m))
            for i in range(m):
                for j in range(i + 1):
                    form = integral(multiply(multiply(q[i], q[j]), h))
                    if form != values[i] * values[j] + Fraction(int(i == j), b):
                        raise ArithmeticError(("sparse form", b, m, i, j))


if __name__ == "__main__":
    test_upper(40)
    test_lower(12)
    print("Checked coefficient bounds through 40 and trace and Gram identities for m=2..12.")
