"""Exact finite checks of the cost recurrence and of the extremizing sequence."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb


def check_schedule(m, jobs):
    """Each job is the radial pair (a,b) of a disk avoiding the origin."""
    costs = [Fraction(m, 2) * (b - a) for a, b in jobs]
    diameters = [b**m - a**m for a, b in jobs]
    s = Fraction()
    for (a, b), price, length in zip(jobs, costs, diameters, strict=True):
        previous, s = s, min(b, s + price)
        assert 0 <= previous <= s <= b
        assert 2 * (s**m - previous**m) <= m * length

    # Try every possible central disk. Outside it, pay for all later jobs.
    endpoints = [0] + [b for a, b in jobs]
    best = min(b + sum(costs[k:]) for k, b in enumerate(endpoints))
    assert s == best and 2 * best**m <= m * sum(diameters)


def check_example(m, n):
    """Check the target lengths and their asymptotic constant by exact bounds."""
    width = Fraction(2, m * n)
    jobs = [(Fraction(i, n) - width, Fraction(i, n)) for i in range(1, n + 1)]
    check_schedule(m, jobs)
    twice_h = sum(b**m - a**m for a, b in jobs)
    assert 1 <= m * twice_h / 2 <= 1 + Fraction(m, n)


def check_chebyshev():
    """Check the doubling identity with leading normalization in integer form."""
    # C_n(z) = 2 T_n(z/2) has coefficient (-1)^k n/(n-k) binom(n-k,k).
    last = [0, 1]
    for j in range(1, 9):
        n = 2**j
        square = [0] * (n + 1)
        for i, x in enumerate(last):
            for k, y in enumerate(last):
                square[i + k] += x * y
        square[0] -= 2
        for k in range(n // 2 + 1):
            assert square[n - 2 * k] * (n - k) == (-1) ** k * n * comb(n - k, k)
        assert not any(square[1::2])
        last = square


def main():
    targets = [(a, b) for b in range(1, 6) for a in range(b)]
    cases = 0
    for m in range(2, 13):
        for jobs in combinations_with_replacement(targets, 4):
            check_schedule(m, jobs)
            cases += 1
        for n in (1, 3, 10, 30, 100):
            check_example(m, n)
    check_chebyshev()
    print(f"{cases} schedules, 55 ray examples and 8 Chebyshev doublings passed.")


if __name__ == "__main__":
    main()
