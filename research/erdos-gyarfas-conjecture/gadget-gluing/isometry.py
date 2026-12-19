"""Checks for ISOMETRY.md. Python 3.12+ and NetworkX 3.7."""
from itertools import combinations, pairwise

import networkx as nx


def shifts(m, a, b):
    # Alternate two perfect matchings on Z_m times two sides.
    order = [v for i in range(m)
             for v in (2 * (((a - b) * i) % m), 2 * (((a - b) * i + a) % m) + 1)]
    assert len(set(order)) == 2 * m
    return order


def isometric(c, dist):
    return all(dist[c[i]][c[j]] == min(j - i, len(c) - (j - i))
               for i, j in combinations(range(len(c)), 2))


def cores(m, a, b, d, girth):
    red, blue = shifts(m, 0, 1), shifts(m, a, b)
    n = 2 * m
    core = nx.Graph()
    nx.add_cycle(core, red)
    nx.add_cycle(core, blue)
    assert core.number_of_edges() == 2 * n and nx.is_bipartite(core)
    assert nx.girth(core) == girth
    s, t = red[0], red[-1]
    blue_dist = blue.index(t)
    c = 1 if (blue_dist + 1) & blue_dist else 3
    assert d > n + 3 and not d & (d - 1)
    target = (n - 2) * d
    assert not target & (target - 1)
    longest = (n - 1) * (d + 1)
    assert longest - girth * d // 2 + c < target < longest + c
    print("core", n, "girth", girth, "return", c, "missed", target)
    if n != 10:
        return
    graph = nx.Graph()
    nx.add_path(graph, blue)
    for j, (x, y) in enumerate(pairwise(red + red[:1])):
        nx.add_path(graph, [x, *range(n + j * d, n + (j + 1) * d), y])
    paths = [len(p) - 1 for p in nx.all_simple_paths(graph, s, t)]
    sizes = sorted(set(paths))
    # Same distance test as EvanDashRust's return_gap_atlas.py, here
    # applied to every simple cycle in the subdivided example.
    dist = dict(nx.all_pairs_shortest_path_length(graph))
    iso = sorted(len(ring) for ring in nx.simple_cycles(graph) if isometric(ring, dist))
    assert paths.count(longest) == 1 and sizes[-1] == longest
    assert sizes[-1] - sizes[-2] >= girth * d // 2 > max(iso) - 2
    print("paths", len(paths), "last lengths", sizes[-2:], "isometric", iso)
    start = len(graph)
    nx.add_path(graph, [s, *range(start, start + c - 1), t])
    assert nx.is_bipartite(graph) and nx.is_biconnected(graph)
    counts = [len(ring) for ring in nx.simple_cycles(graph)]
    assert all(v & (v - 1) for v in counts)
    print("joined order", len(graph), "bivalent", sum(k == 2 for _, k in graph.degree()),
          "cycles", len(counts), "distinct lengths", len(set(counts)))


def diamond_chains(r):
    # Labels in order s,u,v,w,z,t. Combine complete local spectra at
    # distinct ports instead of expanding exponentially many equivalent paths.
    thick = [(0, 1), (1, 2), (3, 4), (4, 5)]
    thin = [4, 0, 3, 2, 5, 1]
    core = nx.Graph(thick)
    nx.add_path(core, thin)
    g = nx.Graph()
    nx.add_path(g, thin)
    weights = {frozenset(edge): {1} for edge in pairwise(thin)}
    for start, end in thick:
        prev = start
        totals = {1}
        for _ in range(r):
            a = len(g)
            b, c, d = a + 1, a + 2, a + 3
            g.add_edges_from([(prev, a), (a, b), (a, c), (b, c), (b, d), (c, d)])
            local = g.subgraph([a, b, c, d])
            costs = {len(p) for p in nx.all_simple_paths(local, a, d)}  # includes connector
            totals = {x + y for x in totals for y in costs}
            prev = d
        g.add_edge(prev, end)
        weights[frozenset((start, end))] = totals
    assert nx.is_biconnected(g) and all(k == 3 for _, k in g.degree())
    spectrum = set()
    for path in nx.all_simple_paths(core, 0, 5):
        sums = {0}
        for e in pairwise(path):
            sums = {x + y for x in sums for y in weights[frozenset(e)]}
        spectrum.update(sums)
    gap = max(b - a for a, b in pairwise(sorted(spectrum)))
    assert gap == 4 * r and gap > 3 * r + 5 - 2
    print("cubic diamond chains", len(g), "vertices, largest gap", gap)


def lift(k):
    red = shifts(7, 0, 1)
    n = len(red)
    m, shift = 2 * k**2 + 1, k**2 - k
    matching = [(red.index(2 * i), red.index(2 * ((i + 3) % 7) + 1)) for i in range(7)]
    core = nx.cycle_graph(n)
    core.add_edges_from(matching)
    assert nx.girth(core) == 6
    g = nx.cycle_graph(n * m)
    for j in range(m):
        for a, b in matching:
            g.add_edge(n * j + a, n * ((j + shift) % m) + b)
    assert nx.is_biconnected(g) and nx.is_bipartite(g)
    for u in g:
        assert sorted(v % n for v in g[u]) == sorted(core[u % n])
    smallest = min(abs(a - b) + 1 for a, b in g.edges() if abs(a - b) > 1)
    radius_at_zero = max(nx.single_source_shortest_path_length(g, 0).values())
    # Diameter is at most twice this eccentricity.
    assert smallest > 4 * radius_at_zero + 1
    print("cubic lift", len(g), "vertices, eccentricity", radius_at_zero,
          "shortest first substitution cycle", smallest)


if __name__ == "__main__":
    cores(5, 2, 3, 16, 4)
    cores(17, 3, 7, 64, 6)
    diamond_chains(6)
    lift(10)
