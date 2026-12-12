"""Exact cross-checks for the bounds in PROOF.md and ESTIMATES.md."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb


def require(test, info):
    if not test:
        raise ArithmeticError(info)


def constants():
    a, b = F(2, 3), F(1, 3)

    def u(i):
        return a**i + b**i

    def v(i):
        return a**i / (1 - a*a) + b**i / (1 - b*b)

    small = F(1, 6) / (1 - F(1, 6)**2) / (1 - F(1, 3))
    require(small == F(9, 35) and F(1, 2) - small > F(1, 250), small)
    high = 1 / (1 - u(3))
    require(1 - u(2) > high*u(4), "pairing successive powers of four")
    low = (1 - u(2)) * (1 + F(1, 8) + u(2)**2) - high*u(4)
    negative = high * v(6) / (1 - v(6)**2) / (1 - u(5)) / (1 - v(7))
    require(low == F(235, 729) < 1 - u(2), low)
    require(negative == F(65941199280, 207460476769), negative)
    require(low - negative > F(1, 250), low - negative)
    print("Lower bound in the long-column case", low - negative)


def partitions(n, maximum):
    if n == 0:
        yield ()
    for k in range(min(n, maximum), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


@cache
def strips(shape, cycles, signed):
    """Remove the final strip by a beta-number move."""
    if not cycles:
        return int(not shape)
    k = cycles[-1]
    scale = len(shape)
    beads = {row + scale - i - 1 for i, row in enumerate(shape)}
    count = 0
    for x in beads:
        y = x - k
        if y < 0 or y in beads:
            continue
        moved = sorted(beads - {x} | {y}, reverse=True)
        smaller = tuple(z for i, h in enumerate(moved)
                        if (z := h - scale + i + 1))
        crossed = sum(y < h < x for h in beads)
        sign = -1 if signed and crossed % 2 else 1
        count += sign * strips(smaller, cycles[:-1], signed)
    return count


@cache
def block_law(k, m):
    """Compare a fixed product of m k-cycles to a random conjugate."""
    size = k*m
    if k == 1:
        return {(1,)*size: 1}
    first = [i + 1 if i % k != k-1 else i + 1 - k for i in range(size)]
    law = Counter()
    for h in permutations(range(size)):
        comm = [0]*size
        for i, j in enumerate(first):
            comm[h[j]] = first[h[i]]
        lengths = []
        unseen = set(range(size))
        while unseen:
            i = min(unseen)
            length = 0
            while i in unseen:
                unseen.remove(i)
                i = comm[i]
                length += 1
            lengths.append(length)
        law[tuple(sorted(lengths, reverse=True))] += 1
    return law


def commutators(cycles):
    law = Counter({(): 1})
    for k, m in Counter(cycles).items():
        combined = Counter()
        for left, x in law.items():
            for right, y in block_law(k, m).items():
                combined[tuple(sorted(left + right, reverse=True))] += x*y
        law = combined
    return law


def coefficient(cycles, d, unsigned):
    poly = [1] + [0]*d
    factors = set(cycles) - {1}
    for k in cycles:
        for i in range(d, k-1, -1):
            poly[i] += poly[i-k]
    for _ in range(2*len(factors) if unsigned else 1):
        for i in range(1, d+1):
            poly[i] += poly[i-1]
    return poly[d]


def check():
    constants()
    tested = 0
    for n in range(1, 8):
        for mu in partitions(n, n):
            law = commutators(mu)
            for shape in partitions(n, n):
                f = strips(shape, (1,)*n, True)
                count = strips(shape, mu, False)
                moment = sum(m * strips(shape, q, True) for q, m in law.items())
                require(count**2 * sum(law.values()) <= f * moment,
                        ("commutator bound", shape, mu))
                d, t = n-shape[0], mu.count(1)
                tail = strips(shape[1:], (1,)*d, True)
                if t >= d and (not d or n-t >= shape[1]):
                    require(count >= tail * comb(t, d), ("lower", shape, mu))
                for unsigned, value in [(True, count), (False, abs(strips(shape, mu, True)))]:
                    require(value <= tail * coefficient(mu, d, unsigned),
                            ("upper", shape, mu, unsigned))
                tested += 1
    print("Shape and weight pairs checked", tested)


if __name__ == "__main__":
    check()
