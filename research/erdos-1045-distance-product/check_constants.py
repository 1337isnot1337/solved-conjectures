"""Check the numerical margins used in large-orders.md with rational arithmetic."""

from fractions import Fraction as F


def q(decimal):
    return F(str(decimal))


def check():
    n = 100_000
    p, low = F(355, 113), F(333, 106)  # upper and lower bounds for pi
    h = p / n
    tau = q(.075)
    inv = q(.003163)  # upper bound on 1/sqrt(n)
    assert inv**2 * n > 1

    # Area, support and radial estimates
    assert (2 * (1 + F(1, n)) + inv)**2 < q(4.02)
    assert q(4.02) + 2 + F(1, n) < q(6.1)
    assert q(6.1) * F(9, 8) < q(6.87)
    assert q(6.1) / 2 < q(1.75)**2
    assert q(1.75) * inv < q(.006)
    assert F(3, 2) * p * q(1.006) * q(6.87) / n < q(.069)**3
    assert q(2.75) * inv < q(.009)
    assert (q(.069) + inv) / q(.991) < tau
    assert (q(6.87) + F(1, 2)) / q(.991)**2 < 8
    assert q(.009) / q(.991) + h**2 < q(.01)
    sin09 = q(.09) - q(.09)**3 / 6
    assert 24 * p * q(6.1) / n < (2 * q(.991) * sin09)**3
    assert (1 + 1 / q(.991)**2) / 2 < q(1.02)
    assert q(3.05) + q(1.02) * q(2.75)**2 + p**2 / n < 12
    assert 2 * (12 * inv + q(.18) * 3 / low) < 1

    # Transport and perimeter
    assert 2 + 2 * h + 2 * p**2 / n < q(2.01)
    assert 1 / q(.99) / (1 - h**2 / 6) < q(1.011)
    assert h**4 * n * (q(1.011) * p)**2 < q(.0002)**2
    assert q(1.011) * p / 2 * (q(.09) + 2 * h) < q(.145)
    assert q(1.98) / (2 + tau**2 / 2) - q(.99) * q(.0027) - q(.0002) > q(.98)
    assert 2 * (q(.145) + q(.0001)) < q(.30)

    # Short and long pairs
    assert 1 / (1 - (p / 10)**2 / 6)**2 < q(1.04)
    assert p**2 / 4 < q(6.05) * 2  # psi(5) > 2
    assert q(1.04) * q(1.1) * F(n, 5 * (n - 1)) < q(.23)
    assert q(1.04) * q(6.05) * tau**2 < q(.04)
    t = low / 10 - h
    cot_bound = (1 - t**2 / 2 + t**4 / 24) / (t - t**3 / 6)
    assert 2 * cot_bound / (low * (1 - F(1, n))) < q(1.97)
    assert q(1.97) * q(2.01) < 2**2 and 2 * q(2.23)**2 > p**2
    assert tau * (2 + q(2.23)) < q(.32)
    # Lower bound on l/n and upper bound on sum_{k<=l} k^2/n^3
    a = F(1, 10) - F(1, n)
    b = F(1, 10) * (F(1, 10) + F(1, n)) * (F(1, 5) + F(1, n)) / 6
    assert 2 - 2 * (4 * a - 4 * p**2 * b) < q(1.24)
    assert 3 - 2 * (9 * a - 24 * p**2 * b) < q(1.38)
    assert max(q(1.38) / 9, q(1.97) / 16) < q(.154)
    assert 2 * (q(1.24) - 4 * q(.154)) < q(1.25)
    assert q(1.01) * q(.154) + 101 * q(1.97) * h**2 < q(.16)
    assert q(1.01) * q(1.25) < q(1.4)

    # Opposite pairs and elimination
    assert q(.16) + q(1.4) / 8 == q(.335) < q(.58)**2
    assert q(1.70) - q(.04) - q(.32)**2 == q(1.5576)
    assert q(.98) - q(.23) - q(.335) == q(.415)
    assert q(.64) * q(.58) + 2 * (1 + h) < q(2.38)
    z = q(1.4)
    assert q(.415) + q(1.5576) * z**2 > q(2.38) * z
    assert 2 * q(1.5576) * z > q(2.38)
    assert q(.23) + q(.04) * z**2 + (q(.58) + q(.32) * z)**2 < q(1.37)
    assert F(1, 2) / (1 - (F(1, 2) + h)**2 / 8)**2 < q(.54)
    assert q(.27) * q(8.04) < q(2.18)
    assert q(.6) * 3 * h < q(.00006)
    assert F(1, 2) / (1 - h**2 / 2) < q(.501)
    assert F(8, n) < q(.009)**2 and q(2.01) < q(1.42)**2
    bound = q(.501) * ((q(2.36) * z**2 + q(1.37)) * q(.009) + q(.00012) * z)
    assert bound + tau * q(1.42) * z + h < q(.18)
    assert F(1, 3) + F(4, 3) * q(.18)**2 < q(.377)
    assert q(.16) + q(1.4) * q(.18)**2 < q(.206)
    assert q(.64)**2 * q(.206) < 4 * q(.101) * q(.21)
    assert 2 < q(1.34) * q(1.493)
    assert q(.98) - q(.23) - q(.206) - q(.101) == q(.443)
    assert q(1.5576) - q(.21) - q(1.34) == q(.0076)
    assert q(1.493) * (q(.377) + h) - q(.98) * q(.377)**2 < q(.425) < q(.443)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
    print("All rational margin checks passed.")
