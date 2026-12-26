"""Finite checks for the many-pivot bounds, without small-order optimality claims."""

from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_examples.py")))
Graph, turan, search = (tools[key] for key in ("Graph", "turan", "clique_search"))


def users(r, m, target):
    """Group profiles by part. A word gives a set of omitted labels per coordinate."""
    k = len(target)
    groups = [[] for _ in target]
    for i in range(k):
        choices = [a for a in range(r) if a != i]
        for word in product(choices, repeat=m):
            pivots = {i} | {j for j in range(k) if target[j] == i and j not in word}
            groups[i].append((tuple((a,) for a in word), pivots))
    return groups


def check_graph(r, m, target, groups, saving, residue=0):
    """Build the graph, check each omission and saturate all remaining pairs."""
    k = len(target)
    h = sum(map(len, groups))
    assert 3 <= k <= r and all(0 <= a < k and i != a for i, a in enumerate(target))
    assert 0 <= residue < r
    size = max(map(len, groups)) + m + 2
    n = k + size * r + residue
    parts = [range(k + a, n, r) for a in range(r)]
    cells = [[p[s] for p in parts] for s in range(m)]
    graph = Graph(n, r)
    missing = set()
    prescribed = []
    singles = set(range(k))
    for s, cell in enumerate(cells):
        singles.update(cell)
        for i in range(k):
            for a, v in enumerate(cell):
                if a != i:
                    graph.join(i, v)
        for other in cells[s + 1:]:
            for a, x in enumerate(cell):
                for b, y in enumerate(other):
                    if a != b:
                        missing.add(frozenset([x, y]))
    for i, group in enumerate(groups):
        seen = set()
        for v, (word, pivots) in zip(parts[i][m:m + len(group)], group, strict=True):
            assert i in pivots and all(j == i or target[j] == i for j in pivots)
            assert word not in seen
            seen.add(word)
            singles.add(v)
            for j in pivots:
                graph.join(v, j)
            for s, letters in enumerate(word):
                assert letters and i not in letters
                assert all(any(a != j for a in letters) for j in pivots)
                for a in letters:
                    pair = (v, cells[s][a])
                    missing.add(frozenset(pair))
                    prescribed.append(pair)

    for p, other in combinations(parts, 2):
        for x, y in product(p, other):
            if frozenset([x, y]) not in missing:
                graph.join(x, y)
    cost = graph.deficit()
    assert cost == (
        turan(n, r) - turan(n - k, r) - k * (r - 1) * m
        + r * (r - 1) * comb(m, 2) + (m - 1) * h - saving
    )
    clique = search(graph.adj)
    for v, w in prescribed:
        assert not graph.adj[v] >> w & 1
        assert clique(graph.adj[v] & graph.adj[w], r - 1)
    clique.cache_clear()
    assert graph.finish(n, singles) <= cost
    assert all(not graph.adj[v] >> w & 1 for v, w in prescribed)
    return n, len(prescribed)


def first_checks():
    samples = []
    for r, m in [(4, 2), (4, 3), (5, 2), (5, 3), (6, 2)]:
        for k in range(3, r + 1):
            target = [(i + 1) % k for i in range(k)]
            samples.append(check_graph(
                r, m, target, users(r, m, target), k * (r - 2)**m, (k - 1) % r
            ))
    print("Cycle assignments", len(samples), "largest order", max(n for n, _ in samples),
          "omitted pairs", sum(c for _, c in samples))


if __name__ == "__main__":
    first_checks()
