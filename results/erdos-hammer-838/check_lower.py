"""Exhaustive finite tests for the counting reduction in LOWER.md.

Run with Python 3.10+ without -O. Only standard-library modules are used.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def examples():
    # Every ordering of six well-separated ordinates.
    yield from permutations(7**k for k in range(6))
    rng = Random(838)
    for _ in range(40):
        yield tuple(rng.sample(range(10_000), 9))


def check(y):
    n = len(y)
    points = tuple(range(n))
    slope = {(i, j): Fraction(y[j] - y[i], j - i)
             for i, j in combinations(points, 2)}
    assert all(slope[i, j] != slope[j, k]
               for i, j, k in combinations(points, 3))
    subsets = [a for k in range(1, n + 1)
               for a in combinations(points, k)]
    joins = fibres = 0
    for sign in (-1, 1):  # upper hull, then lower hull
        # In these coordinates both kinds of chain have increasing slopes.
        value = {ij: sign * v for ij, v in slope.items()}

        def hull(a):
            stack = []
            for j in a:
                while len(stack) > 1 and (
                    value[stack[-2], stack[-1]] > value[stack[-1], j]
                ):
                    stack.pop()
                stack.append(j)
            return tuple(stack)

        chains = [a for a in subsets if hull(a) == a]
        last = {p: [value[a[-2:]] for a in chains
                    if len(a) > 1 and a[-1] == p] for p in points}

        def count_at(p, t):
            return 1 + sum(v <= t for v in last[p])

        # Compare the incremental computation against direct enumeration.
        for q in points:
            total = 1
            bad = 0
            for p in sorted(range(q), key=lambda p: value[p, q]):
                t = value[p, q]
                added = count_at(p, t)
                total += added
                assert total == count_at(q, t)
                bad += total < 2 * added
            assert total == 1 + len(last[q])
            assert 2**bad <= total

        # Test every one-chain fibre, without a path-code restriction.
        for cut in range(1, n):
            left = [a for a in chains if a[-1] < cut]
            right = [b for b in chains if b[0] >= cut]
            counts = Counter(hull(a + b) for a, b in product(left, right))
            joins += sum(counts.values())
            fibres += len(counts)
            for chain, size in counts.items():
                e, f = next((i, j) for i, j in zip(chain, chain[1:])
                            if i < cut <= j)
                t = value[e, f]
                assert size * count_at(e, t) <= len(chains) * count_at(f, t)
    return joins, fibres


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    total = Counter()
    for y in examples():
        joins, fibres = check(y)
        total.update(configurations=1, joins=joins, fibres=fibres)
    print(dict(total))


if __name__ == "__main__":
    main()
