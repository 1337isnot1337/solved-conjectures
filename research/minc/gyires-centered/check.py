"""Exact scalar checks and integral examples for the trace bound."""

from fractions import Fraction as Q
from math import comb, factorial


def logs(x):
    # atanh series with its remaining denominators replaced by the first one.
    t = (x - 1) / (x + 1)
    a = sum(2 * t**i / i for i in range(1, 81, 2))
    return a, a + 2 * t**81 / (81 * (1 - t*t))


def constants():
    lo, hi = logs(Q(4, 3))
    c = Q(731, 1000)
    assert 16 * (Q(1, 3) - lo) < c
    assert 16 * (hi - Q(1, 4)) < Q(61, 100)
    _, hi = logs(Q(3, 2))
    assert Q(1, 2) - hi > c / 8
    assert 2 - 4 * hi > Q(3, 8)
    for n in (5, 15):
        _, hi = logs(Q(n - 1))
        assert (1 - Q(1, n))**2 > c/2 * (1 + hi/2)
    assert c * 16/15 < Q(78, 100)
    assert Q(8, 3) * Q(78, 100)**2 < Q(163, 100) < Q(15, 16) * 4 * Q(45, 100)


def multiply(a, b):
    z = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i + j] += x * y
    return z


def integral_example(p, r):
    # For integer powers integrate the complex monomials directly.
    n = p * r
    h = [comb(p, j)**2 * factorial(p - j) for j in range(p + 1)]
    g = [1]
    for _ in range(r):
        g = multiply(g, h)
    # x = s/(1-s). The integral times n! is P(x)/(1+x)^n.
    a = [g[n - j] * factorial(n - j) * r**j for j in range(n + 1)]
    assert a[0] == factorial(n)
    # Check the derivative estimate coefficientwise after clearing denominators.
    for j in range(n):
        lhs = (n - 1) * ((j + 1) * a[j + 1] - (n - j) * a[j])
        rhs = n * (r - 1) * (a[j - 1] if j else 0)
        assert lhs <= rhs, (n, p, j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    count = 0
    for n in range(2, 65):
        for p in range(1, n + 1):
            if n % p == 0:
                integral_example(p, n // p)
                count += 1
    print("Rational bounds passed. Integral examples:", count)
