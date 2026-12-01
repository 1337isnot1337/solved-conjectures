"""Compare reset-selected digits with exact full-weight greedy prefixes."""

from fractions import Fraction
from functools import cache


@cache
def cap(q, order):
    return sum(
        Fraction(1 << (h - 1 - ((-q) % h)), (1 << h) - 1)
        for h in range(2, order + 1)
    )


def reset_positions(scale, last):
    resets = {}
    for k in range(2 * scale + 1, last + 1):
        order = (4 * k + scale - 1) // scale
        resets[k] = next(q for q in range(k + 1, 2 * k + 1)
                         if cap(q, order) <= Fraction(3, 4))
    return resets


def check_target(scale, numerator, resets):
    start = 2 * scale
    last = max(resets)
    proper = [0] * (2 * last + 1)
    remainder = Fraction(numerator, 1 << start)
    for k in range(1, last + 1):
        if k <= start:
            bit = ((numerator - 1) >> (start - k)) & 1
        else:
            carry = 0
            for i in range(resets[k] - 1, k, -1):
                carry = (proper[i] + carry) // 2
            bit = 1 - ((proper[k] + carry) % 2)
        weight = Fraction(1, (1 << k) - 1)
        assert bit == int(weight <= remainder)
        if bit:
            remainder -= weight
            for i in range(2 * k, len(proper), k):
                proper[i] += 1
    # A lower bound for the full tail, from its first two harmonics.
    tail_lower = Fraction(1, 1 << last) + Fraction(1, 3 << (2 * last))
    assert 0 < remainder <= tail_lower


if __name__ == "__main__":
    for scale in (128, 256):
        resets = reset_positions(scale, 4 * scale)
        for numerator in (1, 2, (1 << scale) // 3, (1 << scale) - 1, 1 << scale):
            check_target(scale, numerator, resets)
        print(f"N={scale}, depth={4 * scale}, five exact greedy comparisons")
