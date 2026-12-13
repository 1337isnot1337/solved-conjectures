"""Checks for EG17-BLOCK-SHORTCUTS.md. Requires NetworkX 3.7."""

from collections import Counter
from heapq import heappop, heappush
from itertools import combinations_with_replacement, permutations
from random import Random

import networkx as nx


def detours(graph):
    """All-pairs longest simple path by explicit enumeration."""
    return {
        (x, y): max(len(p) - 1 for p in nx.all_simple_paths(graph, x, y))
        for x in graph
        for y in graph
    }


def check_distinct(count):
    for h in nx.graph_atlas_g():
        if len(h) < 3 or len(h) > 6 or not nx.is_connected(h):
            continue
        # The required property of an attachment list is tested directly.
        m = len(h)
        components = []
        for i, j in combinations_with_replacement(h, 2):
            components.extend(nx.connected_components(h.subgraph(set(h) - {i, j})))
        dist = dict(nx.all_pairs_shortest_path_length(h))
        longest = detours(h)
        for size in range(3, m + 1):
            for p in permutations(h, size):
                if p[0] > p[-1] or any(set(p).isdisjoint(c) for c in components):
                    continue
                span = sum(2 + longest[x, y] for x, y in zip(p, p[1:]))
                assert span >= 3 * dist[p[0]][p[-1]], (h.edges(), p)
                count["contact orders"] += 1


def check_repeated(rows, d, last, count):
    """Use direct pair comparisons and shortest paths, no interval cover."""
    # Rows in chain order. Label 0 or last denotes an extreme contact.
    r = [(0, 0, 0, 0, 0), *rows, (last, d, d, 0, 0)]
    gap = [[0] * (last + 1) for _ in range(last + 1)]
    adj = [[] for _ in range(len(rows) + last + 1)]

    def edge(x, y, cost):
        adj[x].append((y, cost))
        adj[y].append((x, cost))

    for i, (u, s, e, a, b) in enumerate(r):
        for v, _, end, _, right in r[i + 1 :]:
            if u != v:
                x, y = sorted((u, v))
                gap[x][y] = max(gap[x][y], end - s + a + right)
        if i and i <= len(rows):
            edge(i - 1, i, e - s)
            if 0 < u < last:
                edge(i - 1, len(rows) + u, a)
                edge(i, len(rows) + u, b)
    # Minimal total span subject to all inequalities in the chosen label order.
    position = [0]
    for j in range(1, last + 1):
        position.append(max(position[i] + gap[i][j] for i in range(j)))
    # Shortest walk on the actual chain with equal interior labels identified.
    queue, seen = [(0, 0)], set()
    while queue:
        cost, vertex = heappop(queue)
        if vertex == len(rows):
            break
        if vertex in seen:
            continue
        seen.add(vertex)
        for target, w in adj[vertex]:
            heappush(queue, (cost + w, target))
    else:
        raise AssertionError("broken chain")
    assert position[-1] >= 2 * d + cost, (rows, d, last, cost, position)
    count["chains"] += 1
    count["strict shortcuts"] += cost < d
    count["tight comparisons"] += position[-1] == 2 * d + cost


def sampled_rows(count):
    rng = Random(170064)
    for _ in range(60000):
        n = rng.randint(1, 18)
        last = rng.randint(2, min(n + 1, 8))
        lengths = [rng.randint(1, 100) for _ in range(n)]
        d = sum(lengths)
        rows, s = [], 0
        for i, length in enumerate(lengths):
            label = rng.randint(int(i == 0), last - int(i == n - 1))
            a = rng.randint(0, length)
            b = length - a
            extra = rng.choice([0, 0, rng.randint(0, d)])
            if label == 0:
                extra += max(0, s + length - b)
            if label == last:
                extra += max(0, d - s - a)
            rows.append((label, s, s + length, a + extra, b + extra))
            s += length
        check_repeated(rows, d, last, count)


if __name__ == "__main__":
    counts = Counter()
    check_distinct(counts)
    sampled_rows(counts)
    print(dict(counts))
