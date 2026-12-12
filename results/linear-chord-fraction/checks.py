"""Finite sanity checks, independent of the existence proof. Run with Python 3.12."""
from collections import Counter
from itertools import combinations, permutations
from math import factorial


def subsets(items):
    for size in range(len(items) + 1):
        yield from map(frozenset, combinations(items, size))


def induced(edges, vertices):
    return sum(x in vertices and y in vertices for x, y in edges)


def matching_test():
    # Two disjoint four-vertex paths have initial slack sigma = 0.
    original = [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7)]
    joins = [list(zip(range(4), order)) for order in permutations(range(4, 8))]
    total = 0
    for vertices in subsets(range(8)):
        w = len(vertices)
        if w == 0:
            continue
        e = induced(original, vertices)
        k = w - e
        t = k + w // 5  # target sigma' = 1/5
        events = 0
        for matching in joins:
            added = induced(matching, vertices)
            if 5 * (e + added + 1) > 6 * w:
                assert added >= t
                total += 1
            events += added >= t
        assert events * 4**t <= factorial(4) * 2**w * w**t
    assert total > 0
    return total


def linear_forest(edges):
    neighbors = {}
    for x, y in edges:
        neighbors.setdefault(x, set()).add(y)
        neighbors.setdefault(y, set()).add(x)
    if any(len(row) > 2 for row in neighbors.values()):
        return False
    stack = [v for v, row in neighbors.items() if len(row) == 1]
    while stack:
        x = stack.pop()
        for v in neighbors.pop(x):
            neighbors[v].remove(x)
            if len(neighbors[v]) == 1:
                stack.append(v)
    return not neighbors


def cuts_test():
    # The two critical attachment sites are endpoints of the old path,
    # at distance 4 > K. The tail may reuse the very same sites.
    K = 3
    old = [(0, 1), (1, 2), (2, 3), (3, 4)]
    piece = [(5, 6), (6, 7)]
    joins = [(0, 5), (4, 7)]
    tail = [(0, 8), (8, 9), (9, 10), (10, 4)]
    block = set(range(8))
    vertices = set(range(11))
    counts = Counter()
    for forest in subsets(old + piece + joins + tail):
        if not linear_forest(forest):
            continue
        ends = {v for edge in forest for v in edge}
        kept = forest.difference(tail)
        cut = len(kept.intersection(joins))
        for singles in subsets(vertices - ends):
            W = ends | singles
            p = len(W) - len(forest)
            before = len(W & block) - len(kept)
            n_h = len(W.intersection(range(5)))
            p_h = n_h - len(kept.intersection(old))
            p_g = len(W.intersection(range(5, 8))) - len(kept.intersection(piece))
            assert len(W & {8, 10}) <= 2 * len(W & {9}) + 2 * p
            assert before <= 3 * p + 3 * len(W & {9})
            assert p_h + p_g == before + cut
            assert K * (cut - 2 * before) <= 2 * n_h
            assert K * (induced(joins, W) - p_h) <= n_h
            counts[cut] += 1
    assert set(counts) == {0, 1, 2}
    return [counts[i] for i in range(3)]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so the assertions execute")
    print("Violations checked over all matchings:", matching_test())
    print("Path covers by number of cut edges (0, 1, 2):", cuts_test())
