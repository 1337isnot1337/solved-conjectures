"""Rigorous rational upper bound for the Mahler measure of Boyd's two-variable curve.

All inequalities before the final diagnostic print use integers or fractions.
Jensen, followed by integrating the superlevel lengths of arcosh, gives

 log M(B) = (2/pi) int_0^infty arcsin(1 / (2*(cosh u + sqrt(1+cosh(u)^2)))) du.

The integrand is decreasing.  Use a left-endpoint sum up to 12 and e^(-u)
for the tail.  The quoted 3.14 < pi and 8/3 < e are sufficient.
"""

from fractions import Fraction
from math import isqrt


SCALE = 1 << 48
MESH = 2048


def ceiling(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def ordinate(k):
    """Upper fixed-point value of the integrand at k/MESH."""
    # Truncating the positive cosh series and rounding each term down is safe.
    value = term = SCALE
    for j in range(1, 14):
        term = term * k * k // (MESH * MESH * (2 * j - 1) * (2 * j))
        value += term
    root = isqrt(value * value + SCALE * SCALE)
    z = ceiling(SCALE * SCALE, 2 * (value + root))
    assert 4 * z <= SCALE
    # For z <= 1/4, the series terms from degree five are bounded by
    # (3/40) z^5/(1-z^2) <= z^5/10, since their coefficients decrease.
    return z + ceiling(z**3, 6 * SCALE**2) + ceiling(z**5, 10 * SCALE**4)


def certificate():
    rectangle_sum = Fraction(sum(ordinate(k) for k in range(12 * MESH)), SCALE * MESH)
    # arcsin(z) <= 2z <= 1/(2 cosh u) <= exp(-u).
    assert Fraction(8, 3) ** 12 > 100000
    upper = Fraction(100, 157) * (rectangle_sum + Fraction(1, 100000))
    # log(157/125) = 2 atanh(16/141); retain its first three positive terms.
    y = Fraction(16, 141)
    lower_target = 2 * (y + y**3 / 3 + y**5 / 5)
    assert upper < lower_target
    return upper, lower_target


if __name__ == "__main__":
    upper, target = certificate()
    print(f"log M(B) < {upper} < {target} < log(157/125)")
