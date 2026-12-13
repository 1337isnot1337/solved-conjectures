"""Finite controls for restricting the short return union. Requires NetworkX."""

from collections import Counter, deque
from itertools import combinations

import networkx as nx


def vertices(paths):
    return {v for path in paths for v in path}


def balance(paths, n, counts):
    """Select by the first edge of a short path, with unit vertex weights."""
    prefix = [paths[0][0]]
    while 2 * len(vertices(paths)) > n:
        groups = {}
        for path in paths:
            groups.setdefault(path[1], []).append(path[1:])
        head = max(groups, key=lambda u: len(vertices(groups[u])))
        if 4 * len(vertices(groups[head])) >= n:
            prefix.append(head)
            paths = groups[head]
            counts["extended"] += 1
            continue
        counts["grouped"] += 1
        allowed = set()
        for v, group in groups.items():
            allowed.add(v)
            if 4 * (1 + len({u for w in allowed for u in vertices(groups[w])})) >= n:
                break
        paths = [p for p in paths if p[1] in allowed]
        break
    return prefix, vertices(paths)


def exit_path(graph, blocked, low, v):
    """Shortest exterior path from v until first return or a blocked vertex."""
    outside = set(graph[v]) - blocked - low
    if not outside:
        return None
    queue = deque((v, x) for x in outside)
    seen = outside | {v}
    while queue:
        path = queue.popleft()
        for u in graph[path[-1]]:
            if u in seen:
                continue
            if u in low or u in blocked:
                return path + (u,)
            seen.add(u)
            queue.append(path + (u,))
    raise AssertionError("a cut vertex")


def check(graph, start, end, counts):
    n = len(graph)
    counts["pairs"] += 1
    paths = list(nx.all_simple_paths(graph, start, end))
    lengths = sorted({len(p) - 1 for p in paths})
    for b, next_length in zip(lengths, lengths[1:] + [lengths[-1] + n + 1]):
        g = next_length - b - 1
        if g < 2:
            continue
        short = [p for p in paths if len(p) <= b + 1]
        if 2 * len(vertices(short)) < n:
            continue
        prefix, low = balance(short, n, counts)
        blocked = set(prefix)
        assert len(prefix) <= b and n <= 4 * len(low) <= 2 * n
        assert blocked & low == {prefix[-1]}
        counts["tests"] += 1
        counts["two-sided"] += next_length <= n - 1
        separation = blocked.copy()
        charged, outside = set(), set()
        for v in low - blocked:
            path = exit_path(graph, blocked, low, v)
            if path is None:
                continue
            counts["exits"] += 1
            separation.add(v)
            assert path[-1] in blocked or len(path) - 1 > g
            if len(path) - 1 <= g // 2:
                edge = path[-2:]
                assert edge not in charged
                charged.add(edge)
                counts["leaks"] += 1
            else:
                stem = set(path[1:g // 2 + 1])
                assert not stem & (blocked | low | outside)
                outside.update(stem)
                counts["stems"] += 1
        assert all(u in separation or v in separation or (u in low) == (v in low)
                   for u, v in graph.edges)


def subdivide(graph, step):
    enlarged = nx.Graph()
    for i, (u, v) in enumerate(graph.edges):
        nx.add_path(enlarged, [u, *((i, j) for j in range(step - 1)), v])
    return enlarged


if __name__ == "__main__":
    for mode in ("atlas", "subdivided"):
        counts = Counter()
        if mode == "atlas":
            cases = [(g, list(g)) for g in nx.graph_atlas_g()
                     if len(g) >= 5 and nx.is_biconnected(g)]
        else:
            models = [nx.complete_graph(4), nx.cubical_graph(), nx.petersen_graph(),
                      nx.wheel_graph(7), nx.complete_bipartite_graph(3, 5)]
            cases = [(subdivide(g, step), list(g)) for g in models for step in (4, 7)]
        for graph, terminals in cases:
            for pair in combinations(terminals, 2):
                check(graph, *pair, counts)
        print(mode, len(cases), dict(sorted(counts.items())), flush=True)
