#!/usr/bin/env python3
"""Exact constants and small-graph checks for surplus.md (Python 3.10+).

These test the combinatorial steps without a palette assumption. The small
graphs do not establish the general theorem or the coloring conjecture.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt


def constants():
    lam = Q(8, 25)
    bound = Q(1, 10)
    radius = Q(1, 20)
    split = Q(1, 6)
    assert lam**2 > bound
    assert bound / split == Q(3, 5) < (1 - radius + lam) / 2
    assert 1 - radius - lam > 0
    # A positive reciprocal of a positive affine function is convex.
    values = [split + (1 + z + lam) / 2 + bound / (1 + z - lam)
              for z in (-radius, radius)]
    # For A > split and A <= B <= bound / A, we have A <= sqrt(bound).
    # A + bound / A is nonincreasing there.
    assert split**2 < bound
    values.append(split + bound / split + bound / (1 - radius - lam))
    assert max(values) < 1
    print("upper bounds:", *values)


def partitions(n, s):
    """All partitions into s unlabelled nonempty blocks."""
    blocks = []

    def visit(v):
        if len(blocks) + n - v < s:
            return
        if v == n:
            yield tuple(map(tuple, blocks))
            return
        for block in blocks:
            block.append(v)
            yield from visit(v + 1)
            block.pop()
        if len(blocks) < s:
            blocks.append([v])
            yield from visit(v + 1)
            blocks.pop()

    yield from visit(0)


def test_partition(parts, miss, holes, mu, cross):
    # Allow an arbitrary integral threshold with threshold^2 > cross.
    threshold = isqrt(cross) + 1
    assigned = [[] for _ in parts]
    labelled = set()
    original = gain = 0
    for i, part in enumerate(parts):
        for x in part:
            a = len(miss[x].intersection(part))
            lists = [(len(miss[x].intersection(row)), j)
                     for j, row in enumerate(parts) if j != i]
            best, _ = min(lists)
            assert a <= best and a * best <= cross
            eligible = [(b, j) for b, j in lists if 2 * b <= len(parts[j]) + threshold]
            if eligible:
                b, j = min(eligible)
                assigned[j].append(x)
                labelled.add(x)
                original += a
                gain += b
    for row, extra in zip(parts, assigned):
        for x, y in combinations(row, 2):
            assert y not in miss[x] or x in labelled or y in labelled
        assert len(extra) * (len(row) - threshold) <= 2 * cross
        gain += comb(len(extra), 2)
    assert original >= mu
    assert sum(holes(row + tuple(extra)) for row, extra in zip(parts, assigned)) <= mu + gain


def graphs(n):
    pairs = list(combinations(range(n), 2))
    tested = nontrivial = 0
    for s in range(2, n + 1):
        choices = list(partitions(n, s))
        k, l = divmod(n, s)
        minimum = s * comb(k, 2) + l * k
        for mask in range(1 << len(pairs)):
            miss = [set() for _ in range(n)]
            for t, (x, y) in enumerate(pairs):
                if not mask >> t & 1:
                    miss[x].add(y)
                    miss[y].add(x)

            def holes(row):
                return sum(y in miss[x] for x, y in combinations(row, 2))

            if any(holes(row) == comb(s + 1, 2)
                   for row in combinations(range(n), s + 1)):
                continue
            costs = [sum(map(holes, parts)) for parts in choices]
            mu = min(costs)
            edges = mask.bit_count()
            assert mu <= edges - minimum
            for cost, parts in zip(costs, choices):
                if cost == mu:
                    cross = edges + mu - sum(comb(len(row), 2) for row in parts)
                    test_partition(parts, miss, holes, mu, cross)
                    tested += 1
                    nontrivial += mu > 0
    return tested, nontrivial


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require Python assertions")
    constants()
    counts = [graphs(n) for n in range(2, 6)]
    print("minimizing partitions:", sum(x for x, _ in counts))
    print("with an internal nonedge:", sum(y for _, y in counts))
    assert sum(y for _, y in counts) > 0
