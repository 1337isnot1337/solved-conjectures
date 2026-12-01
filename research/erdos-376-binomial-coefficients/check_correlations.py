"""Check joint overlaps by direct differences, independently of the digit formula."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def allowed(n, p, depth):
    for _ in range(depth):
        n, digit = divmod(n, p)
        if digit > p // 2:
            return False
    return True


def overlap(d, p, depth):
    half = p // 2
    count = 1
    for _ in range(depth):
        digit = (d + half) % p - half
        count *= half + 1 - abs(digit)
        d = (d - digit) // p
    return count


def check(depths):
    bases = tuple(zip((3, 5, 7), depths))
    period = prod(p**k for p, k in bases)
    residues = [n for n in range(period) if all(allowed(n, p, k) for p, k in bases)]
    counts = Counter((y - x) % period for x, y in product(residues, repeat=2))
    for d in range(period):
        assert counts[d] == prod(overlap(d, p, k) for p, k in bases)
    members = set(residues)
    for length in (1, 4, 10):
        values = [sum((t + j) % period in members for j in range(length)) for t in range(period)]
        second = length * len(residues) + 2 * sum((length - d) * counts[d] for d in range(1, length))
        assert Fraction(sum(x*x for x in values), period) == Fraction(second, period)
    print(f"{depths}: checked all {period} shifts and three window lengths")


if __name__ == "__main__":
    for depths in ((1, 1, 1), (2, 2, 1), (2, 1, 2)):
        check(depths)
