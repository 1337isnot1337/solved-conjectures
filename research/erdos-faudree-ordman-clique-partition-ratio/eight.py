"""Exact scalar and intersection checks for EIGHT.md (standard library)."""

from fractions import Fraction as Q
from math import comb, isqrt

SCALE = 10**8
P = [Q(c, 10000) for c in (0, 10000, 6660, 5293, 4838, 5900, 6700, 7500, 10000)]
G = Q("0.30195")
K = Q("0.728")


def root(x):
    """Lower endpoint with error strictly less than 1 / SCALE."""
    return Q(isqrt(x.numerator * SCALE**2 // x.denominator), SCALE)


def check_overlaps():
    count = 0
    for a in range(1, 9):
        for b in range(a, 9):
            for d in range(max(1, a + b - 8), a + 1):
                if a == b == d:
                    continue
                c = comb(d, 2) * (8 - a - b + d) + d * (a - d) * (b - d)
                g = d * root(P[a] * P[b] / (a * b))
                if c:
                    denom = comb(a, 2) * comb(b, 2) * (8 - a) * (8 - b)
                    g += c * root((1 - P[a]) * (1 - P[b]) / denom)
                k = root(root(Q(a * b, 32)))
                if not (G <= g and g + Q(d + c, SCALE) <= Q("0.83")
                        and k >= K - 9 * (g - G)):
                    raise ArithmeticError((a, b, d))
                count += 1
    if count != 62:
        raise ArithmeticError(count)
    return count


def check_margins():
    r = Q("0.073")
    lower = 1 / (56 * r)
    upper = Q(1, 4) - Q(1, 28) + 2 * (r / 4 - Q(1, 56)) / Q("0.17")
    degree = Q("0.574")
    tests = (
        root(Q(2)) * G > Q(1, 2) - r,
        lower > Q("0.2446") > degree * (1 - degree),
        upper < Q("0.219"),
        root(Q(2)) * K > 9 * r,
        2 * K * lower > Q("0.356"),
        degree * Q("0.219") < Q("0.356") ** 2,
    )
    if not all(tests):
        raise ArithmeticError(tests)


if __name__ == "__main__":
    cases = check_overlaps()
    check_margins()
    print(f"Verified {cases} intersection patterns and all scalar comparisons.")
