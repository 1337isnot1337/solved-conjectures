"""Symbolic checks for the one-neighborhood estimate. Python 3 with SymPy."""
from sympy import Rational, cancel, diff, discriminant, symbols


def equal(left, right):
    if cancel(left - right) != 0:
        raise ArithmeticError((left, right))


y, D, p, s, w, c, X, b, delta = symbols("y D p s w c X b delta")
half = Rational(1, 2)
k = 1 - p
t = (y - D) / 2
z = D - k
u = (2 * D + p - y) / 2
g = p - t
T = p * (D + k) - half
equal(T, p * z - 2 * (p - half)**2)
equal(p * (D + k) - 2 * u * z, D * (1 - D) + p * k + z * (y - 1 - z))

# The reflected endpoint in (5), and the minimum at each clipped location.
den = w - 2 * (u - z)
num = 2 * u * z + s * (w - 4 * u) + 2 * s**2
reflected = (2 * u - s - c) * (z - s) + (2 * u - s - z - w) * (c - s)
equal(reflected, num - den * c)
mid = u - w**2 / (8 * den)
large = 2 * u * z / den
equal(num.subs(s, z), den * z)
equal(num.subs(s, u - w / 4), den * mid)
equal(num.subs(s, 0), den * large)
equal(mid.subs(w, 4 * (u - z)), z)
equal(mid.subs(w, 4 * u), large.subs(w, 4 * u))
equal(diff(mid, w, 2), -(u - z)**2 / den**3)

# Substitution into the cut bound, including both sides of its domain.
a, C, R = p - X, X - g, X / (X - g)
equal(a + C, t)
equal(1 + a + 2 * C - y, X - z)
Q = 2 * a * (1 - a) + (1 - a) * C - a * (X - z) / R - 2 * (R - 1)**2 * C**2
equal(p * (D + k) - 2 * u * X - g * (p * z / X + 2 * (u - z)), Q)
equal(p + 2 * (u - z), 2 - y)
equal(p * (D + k - u), p * (2 + y - 3 * p) / 2)

# Lower end of the last interval when the substitution would have X < z.
equal(4 * u * g + p * large.subs(w, 4 * u) - T,
      4 * u * g - p * z**2 / (u + z) + 2 * (p - half)**2)
gap = (3 * delta - b) * z + delta**2 + b**2
equal(4 * u * g - 2 * z**2 + 2 * (p - half)**2,
      gap.subs({delta: 3 * half - y, b: half - p}))
last = gap.subs(D, 1).subs(p, half - b)
equal(discriminant(last, b), half**2 - 9 * delta + delta**2)
if not half**2 - 9 * Rational(36, 1000) + Rational(37, 1000)**2 < 0:
    raise ArithmeticError("discriminant sign")
print("Neighborhood identities and discriminant checks passed.")
