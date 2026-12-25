"""Finite exact illustrations of the digit construction in DIGITS.md."""

from fractions import Fraction
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("digit check failed")


def bit(x, p):
    return int(x * (1 << p)) % 2


def check_two_clusters():
    # r=2. Use only the last pivot of clusters 3 and 4.
    ends = {3: 64, 4: 255}
    sites = sorted(
        ((m - (1 << i) + 1, i, m)
         for j, m in ends.items() for i in range(1, 2*j)),
        reverse=True,
    )
    require(len({p for p, _, _ in sites}) == len(sites) == 12)
    require(min(p for p, _, _ in sites) > 20)
    count = 0
    for x in (Fraction(1, 3), Fraction(5, 17)):
        for filler in (Fraction(0), Fraction(1, 1 << 21) + Fraction(1, 1 << 257)):
            seen = set()
            for target in product(range(2), repeat=len(sites)):
                t = Fraction(1, 1 << 20) + filler
                for (p, i, m), value in zip(sites, target):
                    if bit(x + t / (1 << (1 << i)), m + 1) != value:
                        t += Fraction(1, 1 << p)
                require(t not in seen)
                seen.add(t)
                for (p, i, m), value in zip(sites, target):
                    y = x + t / (1 << (1 << i))
                    require(bit(y, m + 1) == value)
                    count += 1
    return count


def check_inverse():
    # Hold the output of row k fixed. Vary all controls of rows i>k
    # at cluster 3, and read their prescribed bits back from the centers.
    count = 0
    for k in range(1, 5):
        for y in (Fraction(1, 3), Fraction(5, 17)):
            rows = range(k+1, 6)
            seen = set()
            for choices in product(range(2), repeat=len(rows)):
                t = Fraction(1, 1 << 20) + sum(
                    Fraction(b, 1 << (65 - (1 << i)))
                    for i, b in zip(rows, choices)
                )
                x = y - t / (1 << (1 << k))
                words = tuple(bit(x + t / (1 << (1 << i)), 65) for i in rows)
                require(words not in seen)
                seen.add(words)
                count += 1
    return count


if __name__ == "__main__":
    print(check_two_clusters(), "target bits and", check_inverse(), "inverse cases")
