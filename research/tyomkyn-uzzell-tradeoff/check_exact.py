"""Checks and a block-sum evaluator for EXACT.md. Standard library only."""

from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path

Graph = run_path(str(Path(__file__).with_name("check_examples.py")))["Graph"]


def t(n):
    return n * n // 4


def formula(n, m, deficit):
    """Inputs m=floor(2c log2 n), deficit=floor(c n log2 n). Large-order theorem."""
    u = 1 << m
    allowance = deficit - t(n) + t(n - m) + m
    assert allowance >= 0
    g = 0
    for w in range(2, m + 1):
        copies = comb(m, w)
        cost = u - (u >> w) - w
        take = min(copies, allowance // cost)
        allowance -= take * cost
        g += take
        if take < copies:
            break
    k = m + 1
    j = max(0, t(n) - t(n - k) - k - deficit)
    second = u + (u >> j) + 2 * k - 1 if j <= m else 0
    return n - max(u + 2 * m - 1 + g, second)


def weights(m):
    large = [x for x in range(1 << m) if x.bit_count() >= 2]
    large.sort(key=int.bit_count)
    rows = [sum(1 << i for i, y in enumerate(large) if x & y) for x in large]
    sums = [0]
    for i, (x, row) in enumerate(zip(large, rows), 1):
        w = x.bit_count()
        assert row.bit_count() == (1 << m) - (1 << (m - w)) - w
        assert 2 * row.bit_count() >= len(large) + i
        sums.append(sums[-1] + row.bit_count())
    return large, rows, sums


def family_pairs():
    large, rows, sums = weights(4)
    n = len(large)
    full = (1 << n) - 1
    relevant = 0
    for a in range(1 << n):
        hit = [(a & r).bit_count() for r in rows]
        cost = [0]
        for h in hit:
            cost.extend([v + h for v in cost])
        diff = a.bit_count() - n
        for b, w in enumerate(cost):
            g = diff + b.bit_count()
            if g >= 0:
                assert 2 * w >= 2 * sums[g] + (full ^ (a | b)).bit_count()
                relevant += 1
    print("Ordered family pairs", 1 << (2 * n), "applicable", relevant)


def profile_costs():
    # All pairs of distinct-profile supports for m=3 with g>=1, including
    # missing empty/singleton profiles. Account for every possible extra
    # edge on E that stays invisible to both families.
    m = 3
    u = 1 << m
    sums = weights(m)[2]
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(m), 2)]

    def support(a):
        return [i for i in range(u) if a >> i & 1]

    fam = [support(a) for a in range(1 << u)]
    count = 0
    for a in fam:
        for b in fam:
            g = len(a) + len(b) - u - m - 1
            if g < 1:
                continue
            cost = sum(bool(x & y) for x in a for y in b) - sum(
                v.bit_count() for v in a + b
            )
            hidden = sum(all(v & p != p for v in a + b) for p in pairs)
            assert cost - hidden >= sums[g] - m
            count += 1
    print("Profile supports above baseline", count)


def disjoint(m, g, extra):
    u = 1 << m
    large, _, sums = weights(m)
    n = 2 * u + m + extra
    graph = Graph(n, 2)
    parts = [range(m + i, n, 2) for i in range(2)]
    words = [list(range(1, u)), [1 << i for i in range(m)] + large[:g]]
    singles = set(range(m))
    support = {}
    for part, choices in zip(parts, words):
        assert len(part) >= len(choices) + 2
        for i, x in enumerate(part):
            support[x] = word = choices[i] if i < len(choices) else 0
            if word:
                singles.add(x)
            for j in range(m):
                if word >> j & 1:
                    graph.join(x, j)
    for x in parts[0]:
        for y in parts[1]:
            if not support[x] & support[y]:
                graph.join(x, y)
    assert len(singles) == u + 2 * m - 1 + g
    deficit = t(n) - t(n - m) - m + sums[g]
    assert graph.deficit() == deficit
    assert graph.finish(m, singles) == deficit


def examples():
    count = 0
    for m in range(3, 7):
        for g in range((1 << m) - m):
            disjoint(m, g, 4 + (g % 2))
            count += 1
    print("Graphs for the first candidate", count)
    # Just below the increase from m to m+1, each star size must occur.
    for m in range(3, 11):
        u = 1 << m
        k = m + 1
        n = 8 * u * u
        switch = t(n) - t(n - k) - k
        for j in range(m + 1):
            chosen = n - formula(n, m, switch - j)
            assert chosen == max(2 * u + m - 2, u + (u >> j) + 2 * k - 1)
    print("Integer transitions passed.")


if __name__ == "__main__":
    family_pairs()
    profile_costs()
    examples()
