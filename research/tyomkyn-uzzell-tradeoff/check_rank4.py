"""Finite tests of the rank-four component count and the two lower constructions."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_multi.py")))
Graph, turan, search, users = (tools[key] for key in ("Graph", "turan", "search", "users"))


def construction(k, m, full):
    """Try all words or just the mandatory words in each active part."""
    b = k // 2
    target = (1, 0, 0) if k == 3 else (1, 0, 3, 2)
    component = (0, 0, 0) if k == 3 else (0, 0, 1, 1)
    distinguished = (3,) if k == 3 else (3, 1)
    groups = users(4, m, target)
    if not full:
        groups = [
            [(w, z) for w, z in g if len(z) > 1 or max(Counter(w).values()) >= m - 1]
            for g in groups
        ]
    h = sum(map(len, groups))
    n = k + 4 * (m * b + max(map(len, groups)) + 2)
    parts = [range(k + j, n, 4) for j in range(4)]
    graph = Graph(n, 4)
    cells = [[[part[c * m + s] for part in parts] for s in range(m)] for c in range(b)]
    singles = set(range(k))
    missing = set()
    prescribed = []
    for c, rows in enumerate(cells):
        f = distinguished[c]
        for s, row in enumerate(rows):
            singles.update(row)
            for i in range(k):
                if component[i] == c:
                    for j, x in enumerate(row):
                        if j != i:
                            graph.join(i, x)
            for t, other in enumerate(rows):
                if s != t:
                    for j, y in enumerate(other):
                        if j != f:
                            missing.add(frozenset((row[f], y)))
    assert len(missing) == 3 * b * m * (m - 1)

    for i, group in enumerate(groups):
        rows = cells[component[i]]
        for v, (word, pivots) in zip(parts[i][m * b:m * b + len(group)], group, strict=True):
            singles.add(v)
            for z in pivots:
                graph.join(v, z)
            for row, (letter,) in zip(rows, word, strict=True):
                prescribed.append((v, row[letter]))
                missing.add(frozenset(prescribed[-1]))
    for left, right in combinations(parts, 2):
        for x, y in product(left, right):
            if frozenset((x, y)) not in missing:
                graph.join(x, y)
    cost = graph.deficit()
    assert cost == (
        turan(n, 4) - turan(n - k, 4) - 3 * k * m
        + 3 * b * m * (m - 1) + (m - 1) * h - k * 2**m
    )
    assert len(singles) == k + 4 * b * m + h
    clique = search(graph.adj)
    for v, w in prescribed:
        assert clique(graph.adj[v] & graph.adj[w], 3)
    clique.cache_clear()
    assert graph.finish(n, singles) <= cost
    assert all(not graph.adj[v] >> w & 1 for v, w in prescribed)
    return n, len(prescribed)


def overlap_checks():
    """All partial identifications of like labels of the two pairs for m = 2."""
    m = 2
    # A row is the assignment of the second pair's marks of one label.
    # Entries below m point into the first pair, others are fresh.
    maps = [
        tuple(a if a >= 0 else m + s for s, a in enumerate(indices))
        for indices in product(range(-1, m), repeat=m)
        if indices[0] != indices[1] or indices[0] < 0
    ]
    count = 0
    for tail in product(maps, repeat=4):
        seen = set()
        edges = set()
        slots = 0
        for pair, indices in [((0, 1), [range(m)] * 4), ((2, 3), tail)]:
            a, b = [j for j in range(4) if j not in pair]
            for j in (*pair, a):
                for s in range(m):
                    x = (j, indices[j][s])
                    if x in seen:
                        continue
                    for t in range(m):
                        if s == t:
                            continue
                        # Each charge uses one edge of this set. Check that
                        # every possible choice avoids all previous charges.
                        choices = {
                            frozenset((x, (l, indices[l][t])))
                            for l in ((a, b) if j in pair else (b,))
                        }
                        assert choices.isdisjoint(edges)
                        edges.update(choices)
                        slots += 1
            seen.update((j, i) for j in range(4) for i in indices[j])
        # The second pair leaves only label 1 uncharged. Every overlap
        # of this label reduces the number of uncharged new marks by one.
        overlap = sum(a < m for a in tail[1])
        assert slots == (len(seen) - 2 * m + overlap) * (m - 1)
        count += 1
    return count


if __name__ == "__main__":
    samples = [
        construction(k, m, full)
        for k in (3, 4) for m, full in [(2, True), (3, True), (3, False), (4, True), (4, False)]
    ]
    print("Rank-four constructions", len(samples), "largest order", max(n for n, _ in samples),
          "omitted pairs", sum(c for _, c in samples))
    print("Overlaps checked", overlap_checks())
