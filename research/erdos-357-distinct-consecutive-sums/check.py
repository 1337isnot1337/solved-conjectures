"""Finite checks of the residue argument in infinite.md. Standard library only."""

from itertools import combinations
from random import Random


def exponent(b):
    # c = 3/2. The smallest r with 4^r >= b^3 is ceil(c log_2 b).
    return b + ((b**3 - 1).bit_length() + 1) // 2


def modulus(b):
    return 1 << exponent(b)


def valuation(x):
    return (x & -x).bit_length() - 1


def check_bit_permutations():
    trials = 0
    for i in range(8, 64):
        b = i.bit_length() - 1
        v = valuation(i)
        for t in range(3 * b, 3 * b + 8):
            start = t + 1 - v
            assert start >= exponent(b)
            width = exponent(t) - t - 1
            for low in (1, 5, (1 << start) - 1):
                residue = i * pow(low, -1, modulus(b)) % modulus(b)
                for mark in (residue, residue + modulus(b), residue - 3 * modulus(b)):
                    assert valuation(mark) == v
                    images = {
                        (((low + (x << start)) * mark - i) % modulus(t)) >> (t + 1)
                        for x in range(1 << width)
                    }
                    assert len(images) == 1 << width
                    trials += 1
    return trials


def check_disjoint_selection():
    trials = 0
    for count in range(1, 13):
        for scales in combinations(range(12, 24), count):
            covered = set()
            for t in reversed(scales):
                bits = set(range(t + 1, exponent(t)))
                if bits.isdisjoint(covered):
                    covered.update(bits)
            assert {exponent(t) - 1 for t in scales} <= covered
            trials += 1
    return trials


def check_finite_construction():
    last_scale = 48
    u = Random(357).getrandbits(exponent(last_scale)) | 1
    marks = []
    rejections = extras = 0
    for i in range(16, 1040):
        b = i.bit_length() - 1
        step = modulus(b)
        target = 32768 * i**3
        first = target + (i * pow(u, -1, step) - target) % step
        candidates = range(first, first + 16 * b * step, step)
        rejected = set()
        for t in range(b, last_scale + 1):
            bad = [x for x in candidates if 0 < (u * x - i) % modulus(t) < 2 ** (t + 1)]
            rejections += len(bad)
            rejected.update(bad)
            if bad:
                assert t >= exponent(b)
                for x in bad[1:]:
                    d = (x - bad[0]) // step
                    m = modulus(t) // step
                    # Distance and zero condition. The proof uses large b only.
                    rem = d * u % m
                    assert min(rem, m - rem) * step < 2 ** (t + 1)
                    if d < m:
                        assert rem
                    extras += 1
        mark = next(x for x in candidates if x not in rejected)
        assert (u * mark - i) % step == 0
        marks.append(mark)
    gaps = [y - x for x, y in zip(marks, marks[1:])]
    assert gaps[0] > 0 and all(x < y for x, y in zip(gaps, gaps[1:]))
    # Check the original sum condition without using any modular information.
    seen = set()
    for i in range(len(gaps)):
        total = 0
        for gap in gaps[i:]:
            total += gap
            assert total not in seen
            seen.add(total)
    assert rejections and extras
    return len(gaps), len(seen), rejections, extras


if __name__ == "__main__":
    print("bit permutations", check_bit_permutations())
    print("disjoint selections", check_disjoint_selection())
    print("gaps, sums, exclusions, extra exclusions", *check_finite_construction())
