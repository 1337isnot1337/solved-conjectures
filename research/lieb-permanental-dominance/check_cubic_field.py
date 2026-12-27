"""Rational checks for the fixed-list cubic permanent comparison.

Run with Python 3.11 or later. All inequalities use fractions. Decimal
formatting in the output is for readability only.
"""
from fractions import Fraction as Q
from math import factorial


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def log_bounds(x):
    """Enclose a positive rational's logarithm by the atanh series."""
    x = Q(x)
    require(x > 0, "log domain")
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    if x > 2:
        k = x.numerator.bit_length() - x.denominator.bit_length()
        lo, hi = log_bounds(x / (2**k))
        l2, h2 = log_bounds(2)
        return lo + k * l2, hi + k * h2
    y = (x - 1) / (x + 1)
    lo = 2 * sum(y**j / j for j in range(1, 40, 2))
    return lo, lo + 2 * y**41 / (41 * (1 - y**2))


def exponential_minus(x):
    require(0 < x < 1, "exponential range")
    hi = sum((-x)**j / factorial(j) for j in range(15))
    return hi - x**15 / factorial(15), hi


def radial():
    """Check the support used in Peng and Wu's radial estimate."""
    c1 = Q("0.6151")
    require(27 * c1**3 > 36 * Q("0.5588")**3, "normalization")

    def slope(v):
        lo, hi = log_bounds(v)
        a, b = v - 1 - hi, v - 1 - lo
        e, f = exponential_minus(1 / (3 * v))
        lower = Q(3, 4) * (v / (v - 1) - f) * a
        upper = Q(3, 4) * (v / (v - 1) - e) * b
        return a, b, lower, upper

    a, _, left_lo, left_hi = slope(Q("3.99"))
    _, b, right_lo, right_hi = slope(Q(4))
    require(Q(".499") < left_lo <= left_hi < Q(".5"), "left slope")
    require(Q(".5") < right_lo <= right_hi < Q(".501"), "right slope")
    require(b / a - 1 < Q(".005"), "width")

    # H_n - log(n) - gamma is the sum over k >= n of the integrals
    # of (x-k)/x^2 on [k,k+1]. It exceeds 1/(2(n+1)).
    n = 1024
    gamma_upper = sum(Q(1, k) for k in range(1, n + 1))
    gamma_upper -= log_bounds(n)[0] + Q(1, 2 * (n + 1))
    t = Q(1, 12)
    e1_lower = -gamma_upper - log_bounds(t)[1]
    e1_lower -= sum((-t)**j / (j * factorial(j)) for j in range(1, 11))
    j_lower = -log_bounds(4)[1] + 3 * (1 - exponential_minus(t)[1]) + e1_lower
    margin = j_lower - (1 + log_bounds(2 * c1 * b)[1]) / 2
    require(margin > Q(".00003") > Q(".001") * Q(".005"), "radial minimum")
    print("Radial support and normalization passed.")


def binary_entropy_lower(p):
    return -sum(x * log_bounds(x)[1] for x in (p, 1 - p) if x)


def movement():
    points = list(map(Q, (".4", ".7", ".8", ".86", ".9", "1")))
    caps = (Q(21, 32), Q(3, 5), Q(1, 2), Q(41, 100), Q(1, 3))
    for l, r, u in zip(points[:-1], points[1:], caps, strict=True):
        require(Q(1, 2) + 1 / (16 * l) <= u or (1 - l) / l <= u**2, "cap")
        if u >= Q(1, 2):
            entropy = binary_entropy_lower(u)
            spread = 2 * u * (1 - u)
        else:
            entropy = -log_bounds(u)[1]
            spread = 1 - u
        k = 2 * log_bounds(2)[0] / 3 + l / 12
        endpoints = [binary_entropy_lower(p) + p * (entropy / 2 + k * spread)
                     for p in (l, r)]
        require(min(endpoints) > Q(".89"), ("row bound", l, r))
        print(f"Interval [{l}, {r}] gives J >= {float(min(endpoints)):.7f} (rounded).")
    require(-Q(3, 2) * log_bounds(Q(".5588"))[0] < Q(".875"), "log cost")
    require(Q(59, 60) * Q(".89") > Q(".875"), "low count")
    print("Movement obstruction passed.")


if __name__ == "__main__":
    radial()
    movement()
