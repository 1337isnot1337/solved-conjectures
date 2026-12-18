"""Check the order-17 first class certificate in REGULAR.md.

No graph enumeration. For each possible pair of centers, directly
enumerate the possible classes on a representative pair of out-stars.
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb


def polynomial(n, counts):
    x, v, d, w, f = counts
    assert n == 17
    return (
        59964
        + 50293 * x
        - 29466 * w
        - 6248 * w * x
        + 6974 * comb(w, 2)
        - 49584 * f
        - 13129 * f * x
        + 13472 * f * w
        + 25994 * comb(f, 2)
        - 11691 * d
        - 1861 * d * x
        + 2479 * d * w
        + 4800 * d * f
        + 894 * comb(d, 2)
        - 12122 * v
        - 5315 * v * x
        + 3256 * v * w
        + 6224 * v * f
        + 1153 * v * d
        - 1669 * comb(v, 2)
    )


def check_frames(n):
    # The cut is balanced because indegrees equal outdegrees.
    table = defaultdict(list)
    for rest in combinations_with_replacement(range(6), n - 6):
        table[sum(rest)].append(rest)
    total = 0
    possible = set()
    bound = 602
    for chosen in combinations_with_replacement(range(6), 6):
        for rest in table[sum(chosen) + 5 * (n - 12)]:
            total += 1
            x = sum(t >= 3 for t in chosen)
            v = sum(t >= 4 for t in chosen)
            d, w, f = (rest.count(i) for i in (3, 4, 5))
            if polynomial(n, (x, v, d, w, f)) < 0:
                assert x == 0 and 28 * d + 91 * w + 181 * f <= bound
                possible.add("5" * f + "4" * w + "3" * d)
    assert total == 38572

    def above(a, b):
        return a != b and len(a) >= len(b) and all(i >= j for i, j in zip(a, b))

    maximal = sorted(b for b in possible if not any(above(a, b) for a in possible))
    assert maximal == [
        "44443333333",
        "4444433333",
        "44444433",
        "54433333333",
        "544433333",
        "5444433",
        "5533333333",
        "55433333",
        "554433",
        "55533",
    ]
    print(n, "frames", total, "maximal profiles", maximal)


def features(center, row, chosen):
    hits = len(row & chosen)
    if center in chosen:
        return (hits >= 3, hits >= 4, 0, 0, 0)
    return (0, 0, hits == 2, hits == 1, hits == 0)


def pair_charge(n, u, v):
    base = polynomial(n, (0, 0, 0, 0, 0))
    first = polynomial(n, u) + polynomial(n, v) - 2 * base
    both = polynomial(n, tuple(x + y for x, y in zip(u, v))) - first - base
    return (n - 1) * base + comb(n, 2) * (first + (n - 1) * both)


def check_pairs(n):
    sigma, tau = -4623, -2450
    tests = []
    for a, b in ((0, 0), (1, 0), (1, 1)):
        for c in range(6 - a):
            # Centers 0,1. Assign c common successors, then disjoint tails.
            u = set(range(2, 2 + 5 - a)) | ({1} if a else set())
            v = (
                set(range(2, 2 + c))
                | set(range(7 - a, 7 - a + 5 - b - c))
                | ({0} if b else set())
            )
            assert len(u) == len(v) == 5 and len(u & v) == c
            assert 0 not in u and 1 not in v and max(u | v) < n
            freq = Counter()
            for part in combinations(range(n), 6):
                chosen = set(part)
                freq[features(0, u, chosen), features(1, v, chosen)] += 1
            assert sum(freq.values()) == comb(n, 6)
            val = sum(count * pair_charge(n, *key) for key, count in freq.items())
            val += (
                comb(n, 6)
                * (n - 1)
                * (sigma * ((n - 1) * (a + b) - 10) + tau * ((n - 1) * c - 20))
            )
            assert val < 0
            tests.append(val)
    assert len(tests) == 16 and max(tests) == -2529056
    print(n, "pair types", len(tests), "maximum adjusted sum", max(tests))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_frames(17)
    check_pairs(17)
