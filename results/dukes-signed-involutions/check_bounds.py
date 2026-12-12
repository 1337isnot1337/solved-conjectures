"""Rational endpoint checks for the elementary Fourier estimates."""

from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

n = 512
mu = 32
assert mu**2 == 2 * n
lo, hi = F(27, 10), F(11, 4)
exp5 = sum(F(1, factorial(i)) for i in range(6))
assert lo < exp5 and exp5 + F(1, 720) * F(7, 6) < hi
assert hi**5 < 4**4
assert F(1, 4) * (1 - F(3, lo**mu)) > F(249, 1000)
assert sum(F(16, 5) ** i / factorial(i) for i in range(10)) > 22
assert F(1, 4) * (F(249, 1000) - F(1, 22)) > F(1, 20)
assert F(9, 8) / (1 - F(3 * mu, 2 * n)) < F(5, 4)
assert F(8, 9) * (F(2, 5) - F(1, n)) ** 3 > F(1, 18)
assert 1 - F(3, 2 * n) ** 2 / 6 > F(99, 100)
assert (1 + F(200 * n, 297)) / (n - 2) < F(17, 25)
assert 16 * n**3 < 18 * (n - 2) ** 3

# After division by n^(-9/2), substitute the worst n=512.
s = n * n * 23
assert n < 23**2
assert mu - 9 == 23 and F(n, 18) > 28 and F(3 * n, 20) - 3 > 73 and F(n, 5) > 102
limits = [
    (40 * s * n * n * hi**64 / 3**102, F(1, 1000000)),
    (10 * s / lo**23, F(8, 1000)),
    (s / lo**28, F(1, 100000)),
    (12 * s * F(17, 25) ** 73, F(1, 10000)),
]
assert all(a < b for a, b in limits)
err = sum(b for a, b in limits)
assert err < F(1, 100) < F(1, 48)
print("Normalized error less than", err, "versus 1/48")
