"""Replay the overlapping cancellation intervals for Shiu's published run 54–87."""

from fractions import Fraction
from math import lcm


def main():
    harmonic = Fraction(0)
    common_denominator = 1
    full = []
    for n in range(1, 89):
        harmonic += Fraction(1, n)
        common_denominator = lcm(common_denominator, n)
        missing_factor, remainder = divmod(common_denominator, harmonic.denominator)
        assert remainder == 0
        if n >= 53 and missing_factor == 1:
            full.append(n)
        if 2 * 3**3 <= n < 3 * 3**3:
            assert missing_factor % 3 == 0
        if 7 * 11 <= n < 8 * 11:
            assert missing_factor % 11 == 0

    assert full == [53, 88]
    print("Full denominators at 53 and 88. Every index from 54 through 87 has cancellation.")


if __name__ == "__main__":
    main()
