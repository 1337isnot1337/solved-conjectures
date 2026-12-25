"""Verify Hesse's two rows in the scaled monomial basis of the square-mass proof."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod

V = ((31, 9, -2), (9, -12, 4), (-2, 4, 0))
U = ((0, 11, -2), (-11, 0, 4), (2, -4, 0))


def mean(matrix):
    return sum(matrix[i][j] * prod(Fraction(2*k+1, 2) for k in range(i+j))
               for i, j in product(range(3), repeat=2))


def symmetric(i, j):
    """Coefficients of the average of x^i (1-x)^j and its reflection."""
    result = defaultdict(Fraction)
    for p, q in ((i, j), (j, i)):
        for h in range(q+1):
            result[p+h] += Fraction((-1)**h * comb(q, h), 2)
    return result.items()


def expansion():
    terms = defaultdict(Fraction)
    for i, j, k, l in product(range(3), repeat=4):
        weight = (V[i][j]*V[k][l] + U[i][j]*U[k][l]) * factorial(i+j+k+l)
        for (a, x), (b, z) in product(symmetric(i, l), symmetric(j, k)):
            terms[a, b] += weight*x*z
    return {key: c for key, c in terms.items() if c}


if __name__ == "__main__":
    assert (mean(V), mean(U)) == (43, 0)
    assert expansion() == {(0, 0): 1701}
    kappa = Fraction(43**2, 1701)
    c = 12 - (8-kappa)**2/4
    assert c > Fraction(526, 10000)
    print(f"Two rows verified. kappa = {kappa}, c = {c}")
