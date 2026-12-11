"""Exact finite checks for the two carry notes. No prime distribution is assumed."""

from fractions import Fraction
from itertools import product
from math import isqrt, prod
from random import Random


def suffix_test(ranges, cap):
    low, high, den = 1, cap, 1
    for a, b in reversed(ranges):
        low, high, den = low + den*a, high + den*b, 2*den
        if -(-low // den) > high // den:
            return False
    return True


def enumeration(ranges, cap):
    den = 1 << len(ranges)
    for values in product(*(range(a, b+1) for a, b in ranges)):
        w = sum(v << i for i, v in enumerate(reversed(values)))
        if w // den != (w + cap) // den:
            return True
    return False


def test_intervals():
    count = 0
    choices = [(a, b) for b in range(4) for a in range(b+1)]
    for length in range(1, 5):
        for ranges in product(choices, repeat=length):
            for cap in (1, 2, 5):
                assert suffix_test(ranges, cap) == enumeration(ranges, cap)
                count += 1
    expected = [0, Fraction(1, 2), Fraction(3, 4), Fraction(15, 16),
                Fraction(15, 16), 1]
    for h, wanted in enumerate(expected, 1):
        lower = sum(Fraction(b, 2**j) for d, b in [(2, 2), (3, 2), (4, 1)]
                    for j in range(d, h+1, d))
        assert lower == wanted and lower + Fraction(2, 2**h) >= 1
    return count


def proper(n):
    return [d for d in range(2, n) if n % d == 0]


def test_prefixes():
    div = [proper(i) for i in range(1025)]
    count = 0
    for n in range(3, 11):
        for bits in product((0, 1), repeat=n-3):
            fixed = (0, 0, 1, 1) + bits
            ranges = []
            for i in range(max(n*n, 16)+1, 1025):
                low = sum(fixed[d] for d in div[i] if d <= n)
                high = low + sum(d > n for d in div[i])
                assert high >= max(2*low, 2*(i % 2 == 0) + 2*(i % 3 == 0) + (i % 4 == 0))
                ranges.append((low, high))
            assert suffix_test(ranges, 2)
            count += 1
    return count


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def test_first_shifts():
    # m is a multiple of j for each tested j. At such shifts m+j = j*p.
    count = 0
    for m in range(12, 20000, 12):
        if all(prime(1 + m//j) for j in range(1, 5)):
            for j in range(1, 5):
                if 1 + m//j <= 8:
                    continue
                factors = proper(m+j)
                for excluded in (set(), {2, 4, 5}, set(range(2, 9))):
                    assert len(set(factors) - excluded) == (2*(len(proper(j)) + (j > 1))
                                                           - sum(j % d == 0 for d in excluded))
                count += 1
    assert count > 0
    return count


def test_small_factor():
    rng = Random(257)
    for _ in range(1000):
        # Check the shortest-product inequality with multiplicities.
        factors = sorted(rng.choices((2, 3, 5, 7, 11, 13, 17), k=rng.randrange(50, 210)))
        j = rng.randrange(100, 2*len(factors)+1)
        assert prod(factors[:j//100])**50 <= prod(factors)


if __name__ == "__main__":
    print("interval and cap combinations", test_intervals())
    print("fixed support prefixes", test_prefixes())
    print("prime-form shifts", test_first_shifts())
    test_small_factor()
    print("small-factor samples", 1000)
