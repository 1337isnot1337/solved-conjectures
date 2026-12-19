"""Exact arithmetic for the numerical margins in separation.md."""

from fractions import Fraction as F
from math import factorial


def angle_series(x, count):
    return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(count))


def check():
    # Machin's formula with alternating bounds, and the exponential series.
    pi_lo = 16 * angle_series(F(1, 5), 10) - 4 * angle_series(F(1, 239), 11)
    pi_hi = 16 * angle_series(F(1, 5), 11) - 4 * angle_series(F(1, 239), 10)
    e_lo = sum(F(1, factorial(j)) for j in range(11))
    e_hi = e_lo + F(12, 11 * factorial(11))
    c = 2 * e_hi / pi_lo
    assert 2 * e_lo / pi_hi > 1
    assert e_hi**4 < 272

    root_lo = F("1.73205")
    root_hi = F("1.73206")
    assert root_lo**2 < 3 < root_hi**2
    length = 4 - 4 / root_lo  # lower bound for L
    assert 8 * length > F("13.52")
    assert 2 - 2 / root_hi < F(".892")

    # The smallest order where the improved slope is used is n = 273.
    n = 273
    r = F(".06053")
    assert r**2 * n > 1
    area = F("6.27")
    assert (2 + F(1, n) + r) ** 2 + 2 + F(1, n) < area
    assert area / (2 * n) < F(".108") ** 2
    p = 3 * pi_hi / 2 * F("1.108") * F(9, 8) * area
    assert p / F(".892") ** 3 < 272 / (3 * root_hi)

    # Endpoints for the convex function in (8), after cubing.
    for x in (F(1, 272), F(1, 2)):
        assert c**4 / x < (F("13.52") - x) ** 3

    # Use the lower bound for s^(3/4) from (2).
    for x, target in ((F(1, 3), F(1, 8)), (F(1, 16), F(".0199"))):
        assert (x / c) ** 4 > (target / (length - target)) ** 3

    assert F(28, 80) ** 7 * (1 + F(52 * 80, 3)) < 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
    print("All separation and covering margins passed.")
