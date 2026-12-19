"""Exact arithmetic for the finite triangle cases in odd-cycles.md.

The two calculations use the closed coefficient formula and a direct
polynomial expansion over subsets of marked cycles. Run with Python 3.10+.
"""
from fractions import Fraction
from itertools import combinations
from math import comb

LIMIT = 13


def coefficient(q, k, cap=LIMIT):
    answer = Fraction(comb(q, k) * 3**k)
    for h in range(1, (q + 1) // 2 + 1):
        r = 2 * h - 1
        j = k - r - h
        if 0 <= j <= q - r:
            answer += Fraction(
                comb(q, r) * comb(q - r, j) * 3**j,
                2 * comb(cap - h, h - 1),
            )
    return answer


def expanded(q):
    # Powers of (1+3t) by multiplication, then one summand per marked set.
    powers = [[1]]
    for _ in range(q):
        prev = powers[-1]
        powers.append([x + 3 * y for x, y in zip(prev + [0], [0] + prev)])
    poly = list(map(Fraction, powers[q])) + [Fraction(0)] * q
    for r in range(1, q + 1, 2):
        h = (r + 1) // 2
        scale = Fraction(1, 2 * comb(LIMIT - h, h - 1))
        for _ in combinations(range(q), r):
            for j, count in enumerate(powers[q - r]):
                poly[r + h + j] += scale * count
    return poly


def target(s, k):
    return Fraction(comb(s - k - 1, k)) + Fraction(int(s == 2 * k), s + 1)


def check():
    count = 0
    for q in range(1, LIMIT + 1):
        poly = expanded(q)
        ratios = []
        for k in range(3 * q // 2 + 1):
            a, b = coefficient(q, k), target(3 * q, k)
            if a != poly[k] or a < b:
                raise ArithmeticError((q, k, a, poly[k], b))
            if k:
                ratios.append((a / b, k))
            count += 1
        minimum = min(ratios)
        if minimum != (Fraction(3 * q, 3 * q - 2), 1):
            raise ArithmeticError((q, minimum))
        print(f"q={q:2}  minimum positive-degree ratio {minimum[0]} at k={minimum[1]}")
    print(f"{count} finite base coefficients checked twice")
    # Scope guard. Raising the common ceiling to 14 breaks this induction.
    if coefficient(11, 15, 14) >= target(33, 15):
        raise ArithmeticError("expected the ceiling-14 comparison to fail")


if __name__ == "__main__":
    check()
