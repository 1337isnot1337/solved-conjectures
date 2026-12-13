"""Rational checks of the scalar margins in the two Gaussian arguments."""

from fractions import Fraction as F
from math import factorial


def check(condition, statement):
    if not condition:
        raise ArithmeticError(statement)


def exp_bounds(x, n=24):
    """Lower Taylor sum and upper bound from a geometric tail for x >= 0."""
    check(0 <= x < n + 2, "Taylor tail ratio")
    lower = sum(x**k / factorial(k) for k in range(n + 1))
    upper = lower + x**(n + 1) / factorial(n + 1) / (1 - x / (n + 2))
    return lower, upper


def main():
    pi = F(22, 7)  # upper bound
    check(F("3.14")**2 > F(48, 5), "overlap")
    check(exp_bounds(F(64, 125), 4)[0] > F(5, 3), "entropy endpoint")
    for x in (F(2, 5), F(3, 5)):
        check(exp_bounds(x / (2 * (1 - x)))[1] < 1 / (1 - x),
              "entropy derivative endpoint")

    # Lower bound for cos(pi/5) from its exact radical.
    r5 = F("2.23606")
    cosine = (1 + r5) / 4
    check(r5**2 < 5 and cosine > F("0.8"), "cosine")
    check(1 - cosine**2 < F("0.588")**2, "sine")
    check((1 - cosine) / (1 + cosine) < F("0.325")**2, "half tangent")
    check((1 + cosine) / 2 > F("0.9"), "half cosine squared")
    lo, hi = exp_bounds(F(4, 3))
    check((lo + 1 / hi) / 2 > 2 and (hi + 1 / lo) / 2 < F("2.03"),
          "cosh at the split")
    rho = F(7, 12)
    check((hi - 1) / (hi + 1) < rho, "tanh at the split")
    check(lo**2 > 14 and 2 * (1 - F(1, 14)) > pi * F("0.588"),
          "large-u endpoint")

    r = F("0.01")
    total = F("0.0102")
    check(exp_bounds(F(14, 3))[0] > 1 / r, "largest tail ratio")
    check(exp_bounds(F(6))[0] > 400 and F("4.06") / 399 < total, "tail sum")
    A = (1 - r)**2
    p, dp, ddp = map(F, ("0.022", "0.0005", "0.000023"))
    q, dq, ddq = map(F, ("0.011", "0.012", "0.0005"))
    check(2 * total / A < p and 4 * r * total / A**2 < dp
          and 16 * r**2 * total / A**3 < ddp, "P and derivatives")
    check((1 + r) * total / A < q and total / A**2 < dq
          and 4 * r * total / A**3 < ddq, "Q and derivatives")
    check(1 + F("0.325")**2 * F(4, 3) / 2 < F("1.071") < F(5, 3),
          "c versus L prime")
    m = F("1.54")
    check(F("0.9") / rho >= m and m - 2 * q > 1, "G prime")
    numerator = F("0.325") * (1 + F("1.23") * p)
    check(numerator / (1 - (F(4, 9) + 2 * q) / m) < F(1, 2), "K")
    b1, b2 = F("0.105"), F("0.175")
    check(pi / 30 < b1 and numerator / (2 * (1 - 2 * q / m)) < b2,
          "endpoint coefficients")
    check(2 * pi * (b1 * F(5, 9) + b2 * rho) < F("1.02") < 1 / rho,
          "endpoint derivative")
    B = b1 * (1 - F(5, 9) * rho)**2 + b2 * (1 - rho**2)
    check(pi * B < F("0.514") < F(10, 19), "small-u endpoint")

    D = F("3.03")
    first, second, last = map(F, ("0.024", "0.0011", "0.026"))
    check(p + D * dp < first and 2 * dp + D * ddp < second
          and 2 * dq + D * ddq < last, "differentiated products")
    check(2 * first + second + last < 1, "strict concavity")
    check(-F(4, 3) + first + 2 * b1 +
          (F("0.445") + 2 * q + 2 * D * dq) / 2 < 0, "sign at the root")
    print("Passed rational bounds for entropy, contour tails, slopes and endpoints.")


if __name__ == "__main__":
    main()
