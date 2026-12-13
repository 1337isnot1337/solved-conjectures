"""Exact cross-checks for the Gaussian pairing and angular and radial integrals."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial, prod
from random import Random


def check_projection(m, k):
    # P/sqrt(n) = 2 sqrt(t(1-t)) cos(theta) + m t, with m = sqrt(n) sum u_i^3.
    # Integrate on the disk using uniform t in [0,1] and uniform theta.
    disk = sum(
        comb(k, 2*j) * comb(2*j, j) * m**(k-2*j)
        * F(factorial(k-j)*factorial(j), factorial(k+1))
        for j in range(k//2+1)
    )
    # The sphere projection is uniform about m/2 with half width sqrt(1+m^2/4).
    interval = sum(
        comb(k, 2*j) * (m/2)**(k-2*j) * (1+m*m/4)**j / (2*j+1)
        for j in range(k//2+1)
    )
    assert disk == interval


def product_coefficients(rows):
    coefficients = {(0,)*len(rows[0]): 1}
    for row in rows:
        next_terms = defaultdict(int)
        for powers, c in coefficients.items():
            for j, b in enumerate(row):
                new = powers[:j] + (powers[j]+1,) + powers[j+1:]
                next_terms[new] += c*b
        coefficients = next_terms
    return coefficients


@lru_cache(None)
def angular_integral(a, b, s):
    # Integrate (1-t)^a t^b / (1+(1/s-1)t)^(a+b+2) on [0,1].
    if s == 1:
        return sum(F((-1)**j*comb(a, j), j+b+1) for j in range(a+1))
    # Substitute y=1+(1/s-1)t. All powers of y are <= -2.
    return sum(
        comb(a, i)*comb(b, j)*(-1)**(i+b-j)*s**(i-a)
        * (1-s**(a+b+1-i-j))/(a+b+1-i-j)
        for i in range(a+1) for j in range(b+1)
    ) / (1/s-1)**(a+b+1)


def check_pairing(u, v, rng):
    n = len(u)
    q = sum(x*x for x in u)
    assert sum(u) == sum(v) == 0 and sum(x*x for x in v) == q

    def transverse(w):
        a = [rng.randrange(-2, 3) for _ in w]
        s, p = sum(a), sum(x*y for x, y in zip(w, a))
        return [n*q*x-q*s-n*p*y for x, y in zip(a, w)]

    def factors(w):
        return list(zip([1]*n, w, transverse(w), transverse(w)))

    left, right = factors(u), factors(v)
    c, d = product_coefficients(left), product_coefficients(right)
    for s in (F(1, 2), F(15, 16), F(1)):
        weights = [F(1, n), s/q, F(1, 1009), F(-1, 2027)]
        matrix = [[sum(a*b*w for a, b, w in zip(x, y, weights))
                   for y in right] for x in left]
        direct = sum(prod(matrix[i][j] for i, j in enumerate(p))
                     for p in permutations(range(n)))
        wick = radial = 0
        for powers, coeff in c.items():
            a, b, j, k = powers
            term = coeff*d[powers]*prod(x**h for x, h in zip(weights, powers))
            wick += term*prod(map(factorial, powers))
            # In the density change B' = sqrt(s) B the radial integral has
            # rate 1+(1/s-1)t. Remove s^b and include the density multiplier.
            beta = angular_integral(a, b, s) / s**(b+1)
            radial += term*factorial(j)*factorial(k)*factorial(a+b+1)*beta
        assert direct == wick == radial


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for drift in (0, 1, -2, 5, -9):
        for degree in range(15):
            check_projection(F(drift, 2), degree)
    print("75 disk and sphere projection moments passed")
    generator = Random(141)
    for a in ([1, -1], [2, -1, -1], [1, 1, -1, -1], [3, -2, 0, 1, -2],
              [1, 1, 1, -1, -1, -1], [3, -1, 0, 0, 1, -2, -1]):
        for b in (a, [-x for x in a], generator.sample(a, len(a))):
            check_pairing(a, b, generator)
    print("54 exact permutation and Gaussian pairing tests passed")
