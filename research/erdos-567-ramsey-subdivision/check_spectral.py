"""Test the bounded-degree diamond count using exact integer arithmetic."""

from collections import Counter
from itertools import combinations

import networkx as nx


def check(adj, cap, reverse=False):
    """Choose the least admissible q directly from neighbourhood intersections."""
    n = len(adj)
    degree = list(map(len, adj))
    common = {(x, y): adj[x] & adj[y] for x, y in combinations(range(n), 2)}
    q = 3
    for vertices in common.values():
        if any(adj[u] & vertices for u in vertices):
            q = max(q, 1 + len(vertices))

    active = set(range(n))
    count, load = Counter(), Counter()
    while active:
        v = max(active, key=lambda x: (len(adj[x] & active), x if reverse else -x))
        active.remove(v)
        s = adj[v] & active
        link = {x: set() for x in s}
        for x, y in combinations(sorted(s, reverse=reverse), 2):
            if y in adj[x] and max(len(link[x]), len(link[y])) < cap:
                link[x].add(y)
                link[y].add(x)
        low = {x for x in s if len(link[x]) < cap}
        assert all(adj[x] & low == link[x] & low for x in low)
        before = count.total()
        for pages in link.values():
            load.update(pages)
            count.update(combinations(sorted(pages), 2))
        if 2 * len(low) < len(s):
            assert 4 * (count.total() - before) >= len(s) * cap * (cap - 1)

    assert all(load[x] <= cap * degree[x] for x in load)
    assert all(len(common[e]) < q and 2 * c <= (q - 1) * (q - 2)
               for e, c in count.items())

    # U + bI is positive semidefinite. Clear denominators by testing
    # vectors whose x-coordinate is sqrt(degree[x]) times a sign.
    for mask in range(1 << (n - 1)) if n <= 7 else (0, 1, 5, 10, 21):
        cut = sum(c for (x, y), c in count.items() if ((mask >> x) ^ (mask >> y)) & 1)
        assert 4 * cut <= 2 * count.total() + cap * sum(degree)
    return q, count, common


def main():
    tested = repeated = charged = 0
    for graph in nx.graph_atlas_g():
        if not graph:
            continue
        adj = [set(graph[x]) for x in graph]
        for cap in (2, 3):
            for reverse in (False, True):
                q, counts, _ = check(adj, cap, reverse)
                tested += 1
                charged += counts.total()
                repeated += max(counts.values(), default=0) > 1
                if q == 3:
                    assert max(counts.values(), default=0) <= 1
    print("Atlas runs, unordered charges, runs with repetitions:", tested, charged, repeated)

    # Give each wheel vertex private leaves. The rim pairs now meet
    # the large-degree threshold, with codegree exactly two.
    graph = nx.wheel_graph(6)
    for v in range(6):
        for _ in range(48):
            graph.add_edge(v, len(graph))
    adj = [set(graph[x]) for x in graph]
    q, counts, common = check(adj, 2)
    assert q == 3 and counts.total() == 5
    for (x, y) in counts:
        assert len(common[x, y]) == 2
        assert len(adj[x]) * len(adj[y]) >= 2 * len(adj) * (q - 1)
    print("Wheel with private leaves:", len(graph), "vertices,", counts.total(), "charged pairs")


if __name__ == "__main__":
    main()
