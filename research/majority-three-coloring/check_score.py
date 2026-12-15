"""Integer certificate for the starting coloring in TOURNAMENT.md.

Run with Python 3.8+ and assertions enabled. No optimizer is used.
"""

from fractions import Fraction
from math import comb

from check_one import M, bound


def mass(d, a, b, f, fixed, unused, tails):
    """Conditional row score times 3**(a+b), given the source's color.

    fixed counts known matches, unused counts the other colors not yet
    represented among known wins. The own triple is already accounted for.
    tails[h] sums the h highest coefficients of (2+z)^a (1+2z)^b.
    """
    k = d // 2

    def ge(threshold):
        length = a + b + f + fixed + 1 - threshold
        return tails[max(0, min(a + b + 1, length))]

    value = 2 * ge(k) + 3 * ge(k + 1) + 3 * ge(k + 2)
    # Slack one and k+2 wins in another color. Each double must
    # contain the source color and the other used color.
    j = k - 1 - fixed - b
    if d % 2 and not f and 0 <= j <= a:
        value += 2 * unused * comb(a, j)
    return value


DISCOUNT = 640_000_000


def cost(a, b, f, c, d, tails, den):
    if d < 3:
        return None
    numerator = mass(d, a, b, f, 0, 2 - c, tails)
    upper = (M * numerator + den - 1) // den
    return upper - (DISCOUNT if d == 3 else 0)


def check():
    first, later, tail = bound("score", 28, 1849, cost, 6)
    print("First 28 triples", first, "/", M)
    print("Triples 28 to 159", later, "/", M)
    print("At most one degree-three vertex", DISCOUNT, "/", M)
    total = Fraction(first + later + DISCOUNT, M) + tail
    print("Tail below", 1 + int(M * tail), "/", M)
    print("Overall below", 1 + int(M * total), "/", M)
    assert (first, later) == (18_031_212_479, 278_983_444)
    assert tail < Fraction(839_223, M)
    assert total < Fraction(18_951_035_146, M) < 19


if __name__ == "__main__":
    check()
