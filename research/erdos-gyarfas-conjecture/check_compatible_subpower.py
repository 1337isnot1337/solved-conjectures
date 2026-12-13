#!/usr/bin/env python3
"""Physical paths and cycles for the repeatable exchanges in the subpower note."""

from itertools import combinations, product
from random import Random


def trace(rails, links):
    """Delete consecutive pairs in each of the rails and trace both objects."""
    indices = {}
    n = 0
    removed = set()
    protected = set()
    for row in rails:
        if n:
            protected.add(n - 1)
        n += 1
        assert len(row) % 2 == 0
        for i, item in enumerate(row):
            assert item not in indices
            indices[item] = n
            if i % 2 == 0:
                removed.add(n)
            n += 1
        n += 1
    assert len(indices) == 2 * len(links)
    assert not (protected & removed)
    edges = [(i, i + 1) for i in range(n - 1) if i not in removed]
    used = set()
    for i, (a, b) in enumerate(links, n):
        assert a not in used and b not in used
        used.update((a, b))
        edges += [(indices[a], i), (i, indices[b])]
    for closed in (False, True):
        adj = [[] for _ in range(n + len(links))]
        for a, b in edges + ([(0, n - 1)] if closed else []):
            adj[a].append(b)
            adj[b].append(a)
        assert all(len(z) == (1 + closed if i in (0, n - 1) else 2)
                   for i, z in enumerate(adj))
        seen = set()
        prev, v = -1, 0
        while v not in seen:
            seen.add(v)
            choices = [w for w in adj[v] if w != prev]
            if not choices:
                break
            prev, v = v, choices[0]
        assert len(seen) == len(adj) and v == (0 if closed else n - 1)


def caps():
    assignment = {
        (1, 1): ("CAB", "ABC", "BCA"),
        (1, -1): ("BAC", "CBA", "BCA"),
        (-1, 1): ("BAC", "ABC", "ACB"),
        (-1, -1): ("BAC", "ABC", "BCA"),
    }
    options = [None, *product(combinations(range(3), 2), repeat=2)]
    count = 0
    for (b, c), words in assignment.items():
        for i, (u, v, w) in enumerate(words):
            assert v == "ABC"[i]
            for selected in product(options, repeat=3):
                rails = {s: [] for s in "ABC"}
                links = []
                for copy, item in enumerate(selected):
                    if not item:
                        continue
                    for half, (pair, x) in enumerate(zip(item, (u, w))):
                        for j in pair:
                            h = 6 * copy + 3 * half + j
                            rails[x].append((x, h))
                            rails[v].append((v, h))
                            links.append(((x, h), (v, h)))
                assert all(row == sorted(row) for row in rails.values())
                trace([rails["A"], rails["B"][::b], rails["C"][::c]], links)
                count += 2
    return count


def through():
    """An arbitrary H port type, cyclically indexed, with arbitrary layer order."""
    rng = Random(296)
    count = 0
    for r in range(3, 8):
        for signs in product((-1, 1), repeat=r):
            layer_order = list(range(r))
            rng.shuffle(layer_order)
            for mask in product((0, 1), repeat=3):
                rails = [[] for _ in range(r)]
                links = []
                for chain, active in enumerate(mask):
                    if not active:
                        continue
                    for j in range(chain * r, (chain + 1) * r):
                        for i in range(r):
                            rails[i].extend([(j, i, 0), (j, i, 1)])
                            links.append(((j, i, 1), (j, (i + 1) % r, 0)))
                trace([rails[i][::signs[i]] for i in layer_order], links)
                count += 2
    return count


def weights():
    count = 0
    for m in (3, 4):
        for distances in product(range(2, 6), repeat=m - 1):
            for lengths in product(range(1, 6), repeat=m):
                def saving(i, j):
                    return sum(distances[i:j]) - lengths[i] - lengths[j]
                values = {saving(i, j) for i, j in combinations(range(m), 2)}
                if m == 3:
                    assert len(values) > 1 or values == {-2 * lengths[1]}
                else:
                    assert len(values) > 1
                count += 1
    return count


if __name__ == "__main__":
    print("Three bins, paths and cycles", caps())
    print("Through connections, paths and cycles", through())
    print("Distinct weight tests", weights())
