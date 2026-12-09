"""Exact doubling-cycle constants for the carry-cycle checkpoint."""

from fractions import Fraction
from math import factorial


def cycle_min(m):
    assert m > 0 and m % 2 == 1
    unseen = set(range(1, m + 1))
    best = Fraction(m)
    while unseen:
        x = k = next(iter(unseen))
        total = size = 0
        while True:
            unseen.remove(k)
            total += k
            size += 1
            k = (2*k - 1) % m + 1
            if k == x:
                break
        best = min(best, Fraction(total, size))
    return best


def main():
    for d in range(2, 13):
        g = factorial(d)
        two = g & -g
        m = g // two
        c = two * cycle_min(m)
        assert c >= Fraction(g, m.bit_length())
        print(d, m, c)


if __name__ == '__main__':
    main()
