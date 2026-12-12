"""Finite checks for TEN.md. Use Python 3.10+ without -O."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


def degrees(parity):
    for d in combinations_with_replacement(range(parity, 10, 2), 10):
        e = sum(d) // 2
        if e % 4 != parity or max(d) >= sum(x > 0 for x in d) > 0:
            continue
        if sum(comb(x, 2) for x in d) <= 20:
            yield (e, d.count(0), d.count(3), d.count(4), d.count(5))


def tree(deg):
    g = [set() for _ in range(10)]

    def edge(i, j):
        g[i].add(j)
        g[j].add(i)

    for i in range(1, len(deg)):
        edge(i - 1, i)
    j = len(deg)
    for i, d in enumerate(deg):
        for _ in range(d - len(g[i])):
            edge(i, j)
            j += 1
    assert j == 10
    return g


def tree_signings(deg):
    g = tree(deg)
    d = [len(v) for v in g]
    leaves = range(len(deg), 10)
    blocks = (20 - sum(comb(x, 2) for x in d)) // 4
    need = [(4 + d[i] - sum(d[j] for j in g[i])) // 2 for i in range(10)]
    assert min(need) >= 0 and max(need) <= blocks
    assert sum(need) == 4 * blocks
    for i, j in combinations(leaves, 2):
        n = [(-1 if v in (i, j) else 1) for v in range(10)]
        q = [(3 * n[v] - sum(n[k] for k in g[v])) // 2 for v in range(10)]
        assert sum(a * b for a, b in zip(n, q)) == 10
        assert q.count(-2) == 2 and q.count(2) <= 1
        shared = len(g[i] & g[j])
        for common in range(min(need[i], need[j]) + 1):
            miss = blocks - need[i] - need[j] + common
            if miss < 0 or shared + common > 2:
                continue
            h, v = 2 + miss, q.count(2)
            outside = 2 - shared - common
            assert h <= 3 and outside <= 4 - h - v
            t = sum(a > 0 for a in q) + outside
            assert t + h + 2 * v == 10
            assert t - 2 * (4 - h - v) + 4 - h >= 6
            for x in (i, j):
                assert q[next(iter(g[x]))] >= 0
                assert need[x] - common <= 3 - h
    return 2 * comb(len(leaves), 2)


def matching_signings():
    edges = [{i, i + 1} for i in range(0, 10, 2)]
    signs = []
    for a in combinations(range(10), 5):
        plus = set(a)
        split = [e for e in edges if len(plus & e) == 1]
        if len(split) == 1:
            signs.append((plus, split[0]))
    assert len(signs) == 60
    mono = {}
    for a in combinations(range(10), 4):
        block = set(a)
        full = sum(e <= block for e in edges)
        mono[a] = set()
        for k, (plus, split) in enumerate(signs):
            if block <= plus or not block & plus:
                assert full in (1, 2) and len(split & block) == 2 - full
                mono[a].add(k)
        assert len(mono[a]) == [0, 4, 12][full]
    doubles = [a for a in mono if len(mono[a]) == 12]
    for a, b in combinations(doubles, 2):
        if not set(a) & set(b):
            assert len(mono[a] & mono[b]) == 4
    loss = []
    for k in range(3):
        den = 4 if k == 0 else 3
        for a in range(3):
            for b in range(min(k, 1, 2 - a) + 1):
                hi = 1 + a + (a + b == 2)
                assert Fraction(1, 2) - Fraction(1, 2 * hi) <= Fraction(a, den)
        loss.append(Fraction(4 * (5 - 2 * k), den) + 2 * (k == 2))
    return 30 - max(loss)


if __name__ == "__main__":
    assert set(degrees(1)) == {
        (5, 0, 0, 0, 0), (9, 0, 4, 0, 0),
        (9, 0, 2, 0, 1), (9, 0, 0, 0, 2),
    }
    assert set(degrees(0)) == {
        (0, 10, 0, 0, 0), (4, 6, 0, 0, 0), (12, 0, 0, 2, 0),
        *((8, 2 + j, 0, j, 0) for j in range(4)),
    }
    trees = [tree_signings(core) for core in ((5, 5), (3, 5, 3), (3,) * 4)]
    matching = matching_signings()
    assert trees == [56, 42, 30] and matching == 25
    print("Tree contributions", trees, "matching lower bound", matching)
