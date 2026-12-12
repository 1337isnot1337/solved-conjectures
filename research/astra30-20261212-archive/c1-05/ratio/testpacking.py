"""Rational certificates for the seven- and eight-cover inequalities."""

from fractions import Fraction as Q
from math import comb, isqrt

# Squared label and triple masses, then directed prices, in thousandths.
SEVEN = (
    [830, 629, 573, 552, 533, 633, 757],
    [0, 176, 250, 270, 235, 150, 0],
    [
        [78, 80, 82, 125, 163, 163, 159],
        [6, 14, 66, 126, 173, 169, 100],
        [3, 47, 81, 94, 120, 75, 81],
        [5, 48, 79, 88, 54, 70, 80],
        [22, 49, 69, 38, 63, 75, 89],
        [23, 42, 22, 36, 51, 78, 85],
        [22, 15, 26, 39, 52, 67, 82],
    ],
)
EIGHT = (
    [842, 614, 532, 536, 478, 551, 614, 743],
    [0, 181, 289, 286, 283, 223, 150, 0],
    [
        [73, 75, 76, 83, 145, 147, 150, 144],
        [7, 14, 43, 101, 160, 174, 172, 103],
        [3, 40, 68, 88, 108, 121, 77, 83],
        [2, 39, 68, 85, 98, 59, 74, 82],
        [12, 44, 66, 78, 57, 64, 82, 91],
        [15, 40, 54, 32, 43, 64, 75, 87],
        [19, 34, 20, 35, 46, 58, 82, 87],
        [16, 14, 26, 41, 48, 60, 73, 85],
    ],
)


def choices(remaining, slots, smallest=1):
    """All nonempty nondecreasing lists of positive sizes within both limits."""
    if slots:
        for a in range(smallest, remaining + 1):
            yield (a,)
            for tail in choices(remaining - a, slots - 1, a):
                yield (a,) + tail


def lower_root(x):
    return Q(isqrt(10**16 * x.numerator // x.denominator), 10**8)


def check(data, tau):
    u, v, prices = data
    q = len(u)
    if len(v) != q or len(prices) != q or v[0] or v[-1]:
        raise ValueError("invalid certificate dimensions or triple masses")
    total = 0
    pairs = 0
    for a, row in enumerate(prices, 1):
        if len(row) != q or min(row) < 0 or min(u + v) < 0:
            raise ValueError("invalid weights")
        budgets = [sum(row[b - 1] for b in sizes) for sizes in choices(q, a)]
        total += len(budgets)
        h = max(budgets)
        if u[a - 1] + v[a - 1] + h > 1000:
            raise ArithmeticError(("diagonal", a, h))
        for b in range(1, q + 1):
            for d in range(max(1, a + b - q), min(a, b) + 1):
                if a == b == d:
                    continue
                pairs += 1
                c = comb(d, 2) * (q - a - b + d) + d * (a - d) * (b - d)
                # g is a lower bound for 1000 times the inner product.
                g = d * lower_root(Q(u[a - 1] * u[b - 1], a * b))
                if c:
                    denom = comb(a, 2) * comb(b, 2) * (q - a) * (q - b)
                    g += c * lower_root(Q(v[a - 1] * v[b - 1], denom))
                upper = g + Q(d + c, 10**8)
                price = lower_root(Q(row[b - 1] * prices[b - 1][a - 1]))
                if upper + 2 * h > 1000 or g + price < 1000 * tau:
                    raise ArithmeticError((a, b, d, g, upper, price, h))
    print(f"q={q}: verified {total} size lists and {pairs} ordered overlap patterns, tau={tau}.")


if __name__ == "__main__":
    check(SEVEN, Q("0.354"))
    check(EIGHT, Q("0.32"))
    if 2 * Q("0.354")**2 <= Q(1, 4) or 2 * Q("0.32")**2 <= Q(3, 7)**2:
        raise ArithmeticError("endpoint comparison")

