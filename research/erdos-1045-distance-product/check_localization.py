"""Rational certificates for weighted-circle.md and localization.md."""

from fractions import Fraction as F
from itertools import pairwise
from math import comb, factorial


def q(x):
    return F(str(x))


def verify_bernstein(coeffs, depth):
    """Subdivide into halves until every Bernstein coefficient is positive."""
    if min(coeffs) > 0:
        return 1
    assert depth > 0
    left, right = [], []
    while coeffs:
        left.append(coeffs[0])
        right.append(coeffs[-1])
        coeffs = [(u + v) / 2 for u, v in pairwise(coeffs)]
    return verify_bernstein(left, depth - 1) + verify_bernstein(right[::-1], depth - 1)


def circle_polynomial():
    nums = [
        164196,
        308868,
        444445,
        562500,
        654661,
        730572,
        799820,
        856996,
        896781,
        926169,
        952066,
        971902,
        983172,
        989663,
        995103,
        998780,
    ]
    # Work in the variable t=(x+1)/2. Keep degree 17 including the last factor.
    n = len(nums) + 1
    prev = [1] + [0] * n
    cur = [-1, 2] + [0] * (n - 1)
    poly = [F(1, 2)] + [F(0)] * n
    for k, num in enumerate(nums, 1):
        b = F(num, 10**6)
        assert b >= F(k - 1, k) ** 2
        if k == 1:
            assert b >= q(0.16)
        poly = [x + (1 - b) * y for x, y in zip(poly, cur)]
        prev, cur = (
            cur,
            [4 * (cur[i - 1] if i else 0) - 2 * cur[i] - prev[i] for i in range(n + 1)],
        )
    assert poly[-1] == 0
    target = [4 * ((poly[i - 1] if i else 0) - v) for i, v in enumerate(poly)]
    target[0] += q(0.18)
    bernstein = [
        sum(target[j] * F(comb(i, j), comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    ]
    return verify_bernstein(bernstein, 14)


def exp_bounds(x, degree=24):
    """Bound exp(x) by its partial sum and a geometric tail."""
    assert 0 <= x < degree + 2
    total = sum(x**k / F(factorial(k)) for k in range(degree + 1))
    tail = x ** (degree + 1) / factorial(degree + 1) / (1 - x / (degree + 2))
    return total, total + tail


P = F(63, 64)
H = q(0.0491)
PI_LO, PI_HI = F(333, 106), F(355, 113)


def circle_margins():
    # Classical rational lower and upper bounds on pi.
    n = 64
    assert PI_HI / n < H
    assert 16 * PI_HI < 51
    assert 4 * (q(7.63) / 2 - 1) ** 2 > 4 * PI_HI**2 * q(0.8)
    assert q(0.175) / P**2 < q(1.1) ** 2 - 1
    assert (
        q(0.175) > 0
        and exp_bounds(q(0.175))[0] * (1 - F(1, 6) + F(1, 120) - F(1, 5040)) > 1
    )

    s = q(1.65) / n
    lo, hi = exp_bounds(2 * s)
    ch, sh = (hi + 1 / lo) / 2, (hi - 1 / hi) / 2
    assert ch + (ch + 2 * sh) / 3 < q(1.4)
    assert 1 - 1 / exp_bounds(q(3.3))[0] > 1 / exp_bounds(q(0.038))[0]
    assert exp_bounds(q(0.742))[0] > q(2.1)
    assert q(0.75) + q(0.742) - q(1.4) / hi < q(0.25)
    assert s * s + q(1.4) * q(0.038) / n + 1 / (2 * exp_bounds(q(5.5))[0]) < q(0.005)
    assert 1 - 1 / exp_bounds(q(5))[0] > 1 / exp_bounds(q(0.007))[0]
    assert 2 * sum(F(1, j**3) for j in range(1, 12)) + F(1, 11**2) < q(2.41)

    # The convolution estimate, in powers of a and 1/n.
    assert (F(5, n) + F(1, 2)) / 3 < q(0.45) ** 2
    assert (PI_HI**2 / (3 * n) + q(0.007)) / 3 < 2 * q(0.45) * q(0.036) * PI_LO
    assert (q(2.41) / n + q(0.007) ** 2 / 2) / 3 < (q(0.036) * PI_LO) ** 2

    assert exp_bounds(q(3.9))[1] < 51
    r = F(1, 51)
    assert (1 - r) ** 2 <= 17 * r * (r - 1 + q(3.9))
    assert 17 * (2 + PI_HI**2 / 12) < 50


def square_upper(a, b):
    """A rational upper bound on sqrt(a) using b as a trial upper bound."""
    assert a >= 0 and b > 0 and b * b >= a
    return b


def initial_bounds():
    for l, r, low, high, x, y in [
        (0.03, 0.06, 0.582, 0.552, 0.622, 0.245),
        (0.06, 0.175, 0.660, 0.651, 0.6111, 0.4184),
    ]:
        l, r = q(l), q(r)
        assert q(0.8) - q(0.4) * (q(0.105) / l + q(1.4)) / 9 >= q(low)
        a = square_upper(q(0.36) + H**2 / (3 * l), q(x))
        b = square_upper(r, q(y))
        # Use sqrt(l) > 0.17 or 0.24 in the last denominator.
        c = q(0.17 if l == q(0.03) else 0.24)
        assert c * c < l
        assert (a + q(0.45) * b + q(0.036) * H / c) ** 2 < q(high)
        assert q(high) < q(low)
    z = q(0.578)
    assert 3 * z**2 > 1
    a = square_upper(q(0.36) + z**2 / 3, q(0.687))
    b = square_upper(q(0.03), q(0.174))
    assert (a + q(0.45) * b + q(0.036) * z) ** 2 < q(0.6) + q(0.075) * P * z**2
    assert q(0.495) - q(1.4) * q(0.03) - 3 * q(0.15) > 0
    assert (q(1.273) - 1) ** 2 > F(2, 27)
    assert (q(1.074) - 1) ** 2 > F(2, 3) * q(3.4) * H**2
    assert q(0.495) - (q(1.4) + q(2.5) / P**2) * 3 * H**2 > q(0.2) * q(1.273)


def last_row(ymax, alpha, lam, start, shape):
    ymax, alpha, lam, start, shape = map(q, (ymax, alpha, lam, start, shape))
    ycoef = 4 * lam - 50 * H**2 / 3
    bcoef = 2 * lam * (q(0.495) - q(1.4) * ymax * H**2 - 3 * lam)
    base = lam * P / 2 + (P - lam * alpha) ** 2 / 3
    assert ycoef > 0 and bcoef > 0 and 0 < lam <= q(0.2) and P > lam * alpha
    assert (1000 * ymax).denominator == (1000 * start).denominator == 1
    indices = range(int(1000 * start), int(1000 * ymax))
    for j in indices:
        lo, hi = F(j, 1000), F(j + 1, 1000)
        left = ycoef * lo + base + bcoef * shape
        a = q(0.36) * hi + F(1, 3)
        b = q(0.45) * H * hi + q(0.036)
        # left > (sqrt(a)+b)^2
        difference = left - a - b * b
        assert difference > 0 and difference**2 > 4 * a * b * b, (lam, lo)
    return len(indices)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cells = circle_polynomial()
    circle_margins()
    initial_bounds()
    count = sum(
        last_row(*args)
        for args in [
            (3, 1.273, 0.16, 0.65, 0),
            (3, 1.273, 0.125, 0, 3.4),
            (0.65, 1.074, 0.163, 0.4, 0),
            (0.65, 1.074, 0.115, 0, 2.2),
        ]
    )
    print(f"Passed {cells} Bernstein intervals, all constants and {count} final cells.")
