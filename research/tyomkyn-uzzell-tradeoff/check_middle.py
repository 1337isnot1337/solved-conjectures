"""Integer comparisons and construction checks for HALF.md. Standard library."""

from collections import Counter
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
from runpy import run_path

Graph = run_path(str(Path(__file__).with_name("check_examples.py")))["Graph"]


def t(n):
    return n * n // 4


def candidate(n, budget):
    """The maximum of the two candidate types. Assumes the large-order range."""
    m = n.bit_length() - 1
    u = 1 << m
    options = []
    for b in [m, m + 1]:
        for j in range(b):
            radius = (n - b) ** 2 - 4 * (t(n) - budget - b - j)
            if radius < 0:
                continue
            capacity = (1 << (b - 1)) + (1 << (b - 1 - j))
            x = min(capacity, (n - b + isqrt(radius)) // 2)
            if 3 * x >= n and t(n) - x * (n - b - x) - b - j <= budget:
                options.append((x + 2 * b, "star", b, j, x))
    remainder = budget - t(n) + u * (n - m - u) + m
    if remainder >= 0:
        g = 0
        for w in range(2, m + 1):
            cost = u - (u >> w) - w
            copies = comb(m, w)
            take = min(copies, remainder // cost)
            g += take
            remainder -= take * cost
            if take < copies:
                break
        options.append((u + 2 * m + g, "cube", m, g, u))
    return max(options)


def slow(n, budget):
    m = n.bit_length() - 1
    u = 1 << m
    score = 0
    for b in [m, m + 1]:
        for j in range(b):
            capacity = sum(
                not (s & 1 and (s >> 1) & ((1 << j) - 1)) for s in range(1 << b)
            )
            for x in range((n + 2) // 3, capacity + 1):
                if t(n) - x * (n - b - x) - b - j <= budget:
                    score = max(score, x + 2 * b)
    cost = t(n) - u * (n - m - u) - m
    words = sorted([s for s in range(u) if s.bit_count() >= 2], key=int.bit_count)
    if cost <= budget:
        score = max(score, u + 2 * m)
    for i, s in enumerate(words, 1):
        cost += sum(bool(s & w) for w in range(u)) - s.bit_count()
        if cost <= budget:
            score = max(score, u + 2 * m + i)
    return score


def graph_test(n, budget):
    singles, kind, b, j, x = candidate(n, budget)
    graph = Graph(n, 2)
    if kind == "star":
        h = 2 * b
        first = range(h, h + x)
        other = range(h + x, n)
        assert len(other) >= 2
        for i in range(b):
            graph.join(2 * i, 2 * i + 1)
        for i in range(1, j + 1):
            graph.join(1, 2 * i + 1)
        words = sorted(
            (v for v in range(1 << b) if not (v & 1 and (v >> 1) & ((1 << j) - 1))),
            key=int.bit_count,
        )
        assert b + 1 <= x <= len(words)
        for a, w in zip(first, words):
            for i in range(b):
                graph.join(a, 2 * i + (w >> i & 1))
            for z in other:
                graph.join(a, z)
        expected = set(range(h + x))
        assert graph.deficit() == t(n) - x * (n - b - x) - b - j
    else:
        h = b
        left = range(h, h + x)
        right = range(h + x, n)
        words = sorted(range(1, x), key=int.bit_count)[: b + j]
        assert len(right) >= b + j + 2
        profile = dict(zip(left, range(x)))
        profile.update(zip(right, words))
        for a, w in profile.items():
            for i in range(b):
                if w >> i & 1:
                    graph.join(a, i)
        for a in left:
            for z in right:
                if not profile[a] & profile.get(z, 0):
                    graph.join(a, z)
        expected = set(range(h + x + b + j))
    assert len(expected) == singles
    assert graph.deficit() <= budget
    assert graph.finish(h, expected) <= budget
    return kind, b - (n.bit_length() - 1)


def auxiliary_tests():
    """The bound on single vertices from the union/intersection argument."""
    n = 6
    edges = list(combinations(range(n), 2))
    tested = 0
    for mask in range(1 << len(edges)):
        neighbors = [0] * n
        for i, (a, b) in enumerate(edges):
            if mask >> i & 1:
                if neighbors[a] & neighbors[b]:
                    break
                neighbors[a] |= 1 << b
                neighbors[b] |= 1 << a
        else:
            maximal = []
            for s in range(1 << n):
                if all(bool(s >> i & 1) == (s & neighbors[i] == 0) for i in range(n)):
                    maximal.append(s)
            alpha = max(s.bit_count() for s in maximal)
            b = n - alpha
            number = sum(s.bit_count() == alpha for s in maximal)
            if number * 16 <= 7 * (1 << b):
                continue
            # A record distinguishes two vertices whenever any maximal
            # independent set can separate them, even if never actually used.
            records = Counter(
                (a, tuple(s >> i & 1 for s in maximal))
                for i, a in enumerate(neighbors)
                if a
            )
            assert sum(v == 1 for v in records.values()) <= 2 * b
            tested += 1
    print("Auxiliary graphs at high maximum-set density", tested)


if __name__ == "__main__":
    auxiliary_tests()
    totals = Counter()
    for n in [
        80,
        96,
        109,
        118,
        123,
        125,
        126,
        127,
        128,
        129,
        151,
        174,
        196,
        222,
        244,
        249,
        250,
        251,
        252,
        253,
        254,
        255,
        256,
    ]:
        for p, q in [(1, 2), (5, 8), (3, 4)]:
            # Exact floor of (p/q)n log2 n for these moderate orders.
            budget = (pow(n, p * n).bit_length() - 1) // q
            assert candidate(n, budget)[0] == slow(n, budget)
            totals[graph_test(n, budget)] += 1
    print("Constructed graphs by type and excess coordinates", dict(totals))
