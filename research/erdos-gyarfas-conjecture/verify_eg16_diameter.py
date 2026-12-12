"""Finite controls for EG16-DIAMETER.md. Requires NetworkX and Python 3.12."""

from collections import defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

import networkx as nx

from verify_eg16_transfers import bits, cycles


def coordinates(h, left, right, height, d, length):
    """Recover a minimum pair and obtain coordinates from residual distances."""
    g = nx.DiGraph()
    source, sink = -1, -2
    g.add_node(source, demand=-2)
    g.add_node(sink, demand=2)
    for v in h:
        g.add_edge(2 * v, 2 * v + 1, weight=0, capacity=1)
        for u in h[v]:
            g.add_edge(2 * v + 1, 2 * u, weight=1, capacity=3)
        if v in left:
            g.add_edge(source, 2 * v, weight=0, capacity=3)
        if v in right:
            g.add_edge(2 * v + 1, sink, weight=0, capacity=3)
    cost, flow = nx.network_simplex(g)
    assert cost == length
    residual = nx.DiGraph()
    for u, v, data in g.edges(data=True):
        if flow[u][v] < data["capacity"]:
            residual.add_edge(u, v, weight=data["weight"])
        if flow[u][v]:
            residual.add_edge(v, u, weight=-data["weight"])
    for u in g:
        residual.add_edge(-3, u, weight=0)
    p = nx.single_source_bellman_ford_path_length(residual, -3)
    for v in h:
        if not flow[2 * v][2 * v + 1]:
            p[2 * v + 1] = p[2 * v]
    rails = []
    for u, amount in flow[source].items():
        if not amount:
            continue
        rail = []
        while u != sink:
            rail.append(u // 2)
            u, = [v for v, used in flow[u + 1].items() if used]
        rails.append(rail)
    assert len(rails) == 2 and set(rails[0]).isdisjoint(rails[1])
    large = 0
    for a, b in [rails, rails[::-1]]:
        marks = [next(v for v in a if height[v] == i) for i in range(1, d + 1)]
        thresholds = [p[2 * v] for v in marks]
        assert sorted(set(thresholds)) == thresholds
        x = {v: sum(level <= z for level in thresholds) for v, z in p.items()}
        lo = {v: x[2 * v] for v in h}
        hi = {v: x[2 * v + 1] for v in h}
        assert all(hi[v] >= lo[v] and (hi[v] == lo[v] or v in b) for v in h)
        assert sum(hi[v] - lo[v] for v in h) <= d
        large += sum(hi[v] > lo[v] for v in b)
        assert [lo[v] for v in marks] == list(range(1, d + 1))
        assert all(lo[v] == 0 for v in left) and all(hi[v] == d for v in right)
        assert all(max(lo[u] - hi[v], lo[v] - hi[u]) <= 1 for u, v in h.edges)
        for rail in (a, b):
            assert all(lo[v] - hi[u] in (0, 1) for u, v in zip(rail, rail[1:]))
        for i in range(1, d):
            for j in range(i, d):
                inside = {v for v in h if lo[v] <= j and hi[v] >= i}
                for v in inside:
                    if lo[v] > i and hi[v] < j:
                        assert v not in left | right and set(h[v]) <= inside
    return large


def check(g):
    edges = list(g.edges)
    # For each length and edge store the union of co-occurring edges.
    together = defaultdict(lambda: [0] * len(edges))
    short = set()
    shortest = {}
    # One collection of marked vertex pairs per graph, separated by at least 3.
    height = nx.single_source_shortest_path_length(g, 0)
    targets = {v for v in g if height[v] >= 3}
    for mask, vertices in cycles(g, edges):
        n = mask.bit_count()
        if n in (4, 8):
            short.add(mask)
        row = together[n]
        for i in bits(mask):
            row[i] |= mask
        if vertices & 1:
            for t in targets:
                if vertices >> t & 1:
                    shortest[t] = min(n, shortest.get(t, n))
    disjoint = adjacent = 0
    for i, j in combinations(range(len(edges)), 2):
        marks = (1 << i) | (1 << j)
        if any(not c & marks for c in short):
            continue
        values = [n for n, row in together.items() if row[i] >> j & 1]
        assert gcd(*(v - values[0] for v in values)) in (1, 2)
        if set(edges[i]) & set(edges[j]):
            adjacent += 1
        else:
            disjoint += 1
    nonpoint = 0
    for t in targets:
        # The two paths with these free boundaries extend across 0 and t.
        h = g.subgraph(set(g) - {0, t})
        nonpoint += coordinates(
            h, set(g[0]), set(g[t]), {v: height[v] - 1 for v in h},
            height[t] - 2, shortest[t] - 4,
        )
    return disjoint, adjacent, len(targets), nonpoint


def run(name, graphs):
    stats = [0] * 5
    for g in graphs:
        if len(g) < 4 or min(dict(g.degree).values()) < 3 or nx.node_connectivity(g) < 3:
            continue
        stats[0] += 1
        for j, value in enumerate(check(nx.convert_node_labels_to_integers(g)), 1):
            stats[j] += value
    print(name, *stats, flush=True)


if __name__ == "__main__":
    print("input graphs disjoint adjacent minimum-pairs nonpoint-intervals")
    run("atlas", nx.graph_atlas_g())
    for filename in sys.argv[1:]:
        data = nx.read_graph6(Path(filename))
        run(filename, [data] if isinstance(data, nx.Graph) else data)
