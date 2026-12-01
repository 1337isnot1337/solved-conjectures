"""Exact finite checks of the block identity and residual bounds."""

from fractions import Fraction
from math import lcm


def harmonic(word, h):
    value = 0
    for bit in word:
        value = (value << h) + bit
    return Fraction(value, (1 << (h * len(word))) - 1)


def words_through(count):
    words = {}
    for j in range(1, count + 1):
        value = 1 - sum(harmonic(words[j // h], h) for h in range(2, j + 1))
        period = lcm(*range(1, j + 1))
        numerator = Fraction(value) * ((1 << period) - 1)
        assert numerator.denominator == 1
        bits = format(int(numerator), f"0{period}b")
        words[j] = tuple(map(int, bits))
        assert harmonic(words[j], 1) == value
    return words


def verify(count, length):
    words = words_through(count)
    depth = (count + 1) * length
    precision = depth + depth.bit_length() + 16
    unit = 1 << precision
    lower = upper = 0
    for j, word in words.items():
        assert length % len(word) == 0
        for r in range(1, length + 1):
            if word[(r - 1) % len(word)]:
                denominator = (1 << (j * length + r)) - 1
                quotient, remainder = divmod(unit, denominator)
                lower += quotient
                upper += quotient + bool(remainder)
    target = unit >> length
    assert 3 * (target - upper) >= unit >> depth
    assert target - lower <= unit >> depth
    return depth


if __name__ == "__main__":
    for count in range(1, 8):
        period = lcm(*range(1, count + 1))
        for length in (period, 2 * period):
            print(f"blocks={count} N={length} depth={verify(count, length)}")
