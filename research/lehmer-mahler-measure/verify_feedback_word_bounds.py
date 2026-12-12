"""Exact finite checks for interval routing, binary fibers, and factor separation."""

from collections import Counter
from fractions import Fraction
from itertools import accumulate
from math import factorial
from random import Random


def check_routing(source, capacity, width):
    n = len(source)

    def load(indices):
        slots = {j for i in indices for j in range(i, i + width + 1)}
        return Fraction(sum(source[i] for i in indices), sum(capacity[j] for j in slots))

    scale = max(load(range(i, j)) for i in range(n) for j in range(i + 1, n + 1))
    for mask in range(1, 1 << n):
        assert load([i for i in range(n) if mask & (1 << i)]) <= scale
    prefix = [0, *accumulate(source)]
    served = [0]
    for j, cap in enumerate(capacity):
        served.append(min(prefix[min(j + 1, n)], served[-1] + scale * cap))
    assert served[-1] == prefix[-1]
    assigned = [0] * len(capacity)
    for i, size in enumerate(source):
        row = [max(0, min(prefix[i + 1], b) - max(prefix[i], a))
               for a, b in zip(served, served[1:])]
        assert sum(row) == size
        for j, mass in enumerate(row):
            assert not mass or i <= j <= i + width
            assigned[j] += mass
    assert all(m <= scale * cap for m, cap in zip(assigned, capacity))


def conditioned_collision():
    # H = X^2-X-1 and HJ = H^2; residues are given by a value and derivative.
    counts = Counter({(0, 0, 0, 0): 1})
    for _ in range(16):
        following = Counter()
        for (a, b, c, d), count in counts.items():
            for bit in (0, 1):
                following[b + bit, a + b, a + d, b + c + d] += count
        counts = following
    fibers = Counter()
    for z, count in counts.items():
        fibers[z[:2]] += count
    total = sum(counts.values())
    equal = sum(Fraction(count**2, total * fibers[z[:2]]) for z, count in counts.items())
    assert 0 < equal < 1
    assert equal <= Fraction(len(fibers) * max(counts.values()), total)
    assert max(fibers.values()) > max(counts.values())


def main():
    random = Random(359)
    for width in range(1, 5):
        for n in range(1, 7):
            for _ in range(12):
                check_routing([random.randrange(1, 8) for _ in range(n)],
                              [random.randrange(1, 8) for _ in range(n + width)], width)
    t = Fraction(8, 9)
    lower = sum(t**j / (2*j * (2*j - 1)) for j in range(1, 6))
    log_three_upper = Fraction(11, 10)
    assert sum(log_three_upper**j / factorial(j) for j in range(6)) > 3
    assert lower > Fraction(551, 1000) > Fraction(1001, 2000) * log_three_upper
    conditioned_collision()
    print("288 rational routing problems, the conditional collision check, and the entropy margin passed")


if __name__ == "__main__":
    main()
