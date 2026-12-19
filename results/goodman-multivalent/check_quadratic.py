"""Rational upper bounds for the finite inequalities in quadratic.md."""

from fractions import Fraction as Q
from math import isqrt


def root_ceiling(x):
    """Round sqrt(x) upwards to a multiple of 1/1000, including at zero."""
    return Q(isqrt(x.numerator * 10**6 // x.denominator) + 1, 1000)


def bounds(n):
    N = n - 1
    D = Q(1, 10) if n == 5 else Q(12, n * n - 1)
    a = 1 - D / 2
    L = (6 if n == 6 else 12) * a
    assert 4 * a > 3 and L > 1
    rho = Q(2 * N - 3, 2 * N + 1)
    h = 1 + 3 * rho**2 - Q(8, 3) * rho**2 * (1 - rho**2)
    C2 = rho ** (3 - 2 * N) * h / (8 * (1 - rho)**2 * (1 - rho**2)**2)
    U2 = sum(Q(((N - i) * (N - i + 1))**2, 2 * i - 1)
             for i in range(1, N)) / N**2
    V2 = sum(Q((N + 1 - i - j - k)**2,
               (2 * i - 1) * (2 * j - 1) * (2 * k - 1))
             for i in range(1, N - 1)
             for j in range(1, N - i)
             for k in range(1, N + 1 - i - j))
    phase = Q(2, N * (2 * N - 1)) / (4 * a - 3)
    loss = Q(4, 3) * (n - 3) * L / (L - 1) + int(n == 5)
    cost = (2 * root_ceiling(C2) + 2 * N - 1
            + 2 * root_ceiling(U2 / (2 * N - 1)) + phase
            + 3 * root_ceiling(Q(N - 1)) + root_ceiling(D * V2) + loss)
    budget = Q(n * (n * n - 1), 6) + 4 * a * (n - 2)
    return cost, budget


if __name__ == "__main__":
    for n in range(5, 20):
        upper, lower = bounds(n)
        assert upper < lower
        print(n, "cost at most", upper, "budget at least", lower)
