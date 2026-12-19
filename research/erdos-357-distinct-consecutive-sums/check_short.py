"""Exact examples for short-lengths.md. Python 3, with assertions enabled."""

from fractions import Fraction
from math import factorial


def marks(t):
    """Enclose 4 K^2 exp(i/K) between scaled integers using outward arithmetic."""
    k2 = 2 * t + 1  # 2K
    unit = 10**30
    x = Fraction(2, k2)
    # exp(x) lies between this partial sum and the sum plus twice the next term:
    # every ratio in the remainder is at most x < 1/2.
    assert 0 < x < Fraction(1, 2)
    series = sum(x**j / factorial(j) for j in range(16))
    lo = int(series * unit)
    hi = int((series + 2 * x**16 / factorial(16)) * unit) + 1
    left = right = k2**2 * unit
    for _ in range(k2 // 4 + 1):
        assert left // unit == right // unit
        yield left // unit
        left = left * lo // unit
        right = (right * hi + unit - 1) // unit


def initial_lengths(t, cutoff):
    b = list(marks(t))
    m = len(b) - 1
    gaps = [y - x for x, y in zip(b, b[1:])]
    assert gaps[0] > 0 and all(x < y for x, y in zip(gaps, gaps[1:]))
    sums = set()
    for h in range(1, cutoff + 1):
        for i in range(m - h + 1):
            v = b[i + h] - b[i]
            assert v not in sums
            sums.add(v)
    assert len(sums) == m * cutoff - cutoff * (cutoff - 1) // 2
    # Exhibit an actual failure at a longer length in the same finite example.
    for h in range(cutoff + 1, m + 1):
        for i in range(m - h + 1):
            v = b[i + h] - b[i]
            if v in sums:
                left = 0
                for right in range(1, m + 1):
                    while b[right] - b[left] > v:
                        left += 1
                    if b[right] - b[left] == v and right - left < h:
                        return t, m, gaps[-1], cutoff, m * cutoff - cutoff * (cutoff - 1) // 2, (
                            left, right, i, i + h, v
                        )
                raise AssertionError("earlier witness missing")
            sums.add(v)
    raise AssertionError("expected a longer collision")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for sample in [(480, 12), (10180, 18), (21225, 16), (25148, 22)]:
        print(initial_lengths(*sample))
