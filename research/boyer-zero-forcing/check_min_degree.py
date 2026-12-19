"""Exact checks for minimum-degree.md. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


ROWS = [
    (4, Q(1, 5), Q(4, 3), Q(16384, 50625)),
    (5, Q(1, 3), Q(9, 7), Q(33534, 117649)),
    (6, Q(3, 7), Q(5, 4), Q(117703125, 481890304)),
    (7, Q(1, 2), Q(6, 5), Q(74358, 390625)),
]


def removal(n, size, d):
    return Q(comb(size, d), comb(n, d)) * (1 + Q((d - 1) * (n - size), n - d))


def verify():
    samples = count = 0
    for d, p, a, value in ROWS:
        assert value == a**d * p**(d - 2) * (1 - p) * (d - (d - 1) * a * p)
        assert value < a - 1
        assert d - 2 > p / (1 - p) + (d - 1) * a * p / (d - (d - 1) * a * p)
        assert (1 + (d - 1) * (1 - a * p)) / 2 >= 2 * a * p
        for n in range(d + 1, 14):
            for size in range(n + 1):
                events = sum(0 in chosen and sum(v in chosen for v in range(1, d + 1)) >= d - 1
                             for chosen in combinations(range(n), size))
                assert removal(n, size, d) == Q(events, comb(n, size))
                samples += 1
        for n in range(2 * d + 1, 126):
            for k in range(d, min((n - 1) // 2, int(n * p)) + 1):
                size = int(a * k)
                x = Q(size, n)
                b = n * removal(n, size, d)
                assert b <= n * x**d * (d - (d - 1) * x)
                assert b <= Q((k + 1) * (size - k + 1), n - k + 1)
                count += 1
    print(samples, "sampling identities and", count, "bounds checked")
    ratio_count = 0
    for n in range(30, 301):
        for j in range(2, n // 10):
            prev, cur, nxt = (comb(n - i - 1, i) for i in (j - 2, j, j + 1))
            assert Q(9 * n * prev, j * cur) <= Q(3645, 2048) < Q(17, 9)
            assert (n - j) * cur - 9 * n * prev >= (j + 1) * nxt
            ratio_count += 1
    print(ratio_count, "degree-three ratio comparisons checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
