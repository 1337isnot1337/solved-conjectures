"""Exact cross-checks for the Boros–Moll formulas. No asymptotic claim is tested."""

from fractions import Fraction as Q
from math import comb, factorial, prod


def coefficient(n, k):
    if 0 <= k <= n:
        return comb(n + k, k) * comb(2 * (n - k), n - k)
    return 0


def rising(a, n):
    return prod(a + j for j in range(n))


def check_moments(limit):
    # Compare the simultaneous law, beta-integral formula and differential recurrence.
    for n in range(limit + 1):
        s = prod(1 - Q(1, 16 * i * i) for i in range(1, n + 1))
        for b in range(n + 2):
            a = n - b
            rhs = (4 * a + 2) * coefficient(n, b) + 2 * (n + b) * coefficient(n, b - 1)
            assert (n + 1) * coefficient(n + 1, b) == rhs
            if a >= 0:
                beta = factorial(n + b) * rising(Q(1, 2), a) / rising(Q(3, 2), 2 * n)
                assert comb(n, b) * 4 ** (n + a) * s * beta == coefficient(n, b)
                integral = Q(rising(Q(1, 2), a) * rising(Q(1, 2), b), factorial(n))
                assert 4**n * comb(n + b, 2 * b) * integral == coefficient(n, b)


def check_upper(limit):
    # Compare the Laurent-polynomial expansion (9) with the reversed moments.
    rows = [[Q(1)], [Q(1, 2)]]
    for q in range(2, limit + 1):
        row = rows[-1] + [Q(0)] * (1 - q % 2)
        for b, value in enumerate(rows[-2]):
            row[b + 1] -= value
        rows.append(row)
    for q, row in enumerate(rows):
        for n in range(limit + 1):
            value = comb(2 * q, q) * sum(
                c * comb(2 * (n - b), n - b) for b, c in enumerate(row) if b <= n
            )
            if 2 * n >= q:
                assert value == coefficient(n, n - q)
            else:
                assert 4 * abs(value) <= 10**q
    t = Q(1, 32)
    unit = 10 * t * (1 + 10 * t) / (2 * (1 - 100 * t**2) ** 3)
    assert 0 < unit < 1
    assert 2 * (1 - 7 * t) * (1 - 49 * t**2) * (1 - unit) > 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_moments(24)
    check_upper(24)
    print("Moment and row identities through 24 and the upper-layer majorant passed.")
