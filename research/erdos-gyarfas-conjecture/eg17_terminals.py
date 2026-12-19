"""Finite checks of EG17-TERMINALS.md. Requires NetworkX 3.7."""

from collections import Counter
from itertools import combinations
from math import gcd

import networkx as nx


def compatible(p, q, graph, ext, root):
    # Two disjoint tails from the root may meet only at their start.
    target = graph.subgraph(ext | {p, q}).copy()
    if target.has_edge(p, q):
        target.remove_edge(p, q)
    return any(root in path[1:-1] for path in paths(target, p, q))


def paths(graph, x, y):
    return nx.all_simple_paths(graph, x, y)


def three_connected(graph):
    return (
        len(graph) >= 4
        and min(dict(graph.degree).values()) >= 3
        and all(
            nx.is_biconnected(
                nx.subgraph_view(graph, filter_node=lambda u, v=v: u != v)
            )
            for v in graph
        )
    )


def check_weighted(graph, c):
    """For each edge, find the arc comparisons used by the weighted lemma."""
    if not three_connected(graph):
        return
    for root in graph:
        if graph.degree(root) != 3:
            continue
        c["rooted"] += 1
        remaining = graph.copy()
        remaining.remove_node(root)
        cycles = list(nx.simple_cycles(remaining))
        components = []
        for cycle in cycles:
            exterior = graph.copy()
            exterior.remove_nodes_from(cycle)
            components.append(nx.node_connected_component(exterior, root))
        for a, b in remaining.edges:
            c["edges"] += 1
            candidates = [
                (len(ext), i)
                for i, (cycle, ext) in enumerate(zip(cycles, components))
                if a in cycle
                and b in cycle
                and ((cycle.index(a) - cycle.index(b)) % len(cycle))
                in {1, len(cycle) - 1}
            ]
            _, index = max(candidates)
            cycle, ext = cycles[index], components[index]
            assert set(graph) == set(cycle) | ext
            assert graph.subgraph(cycle).number_of_edges() == len(cycle)
            assert all(set(graph[v]) & ext for v in cycle)
            assert any(
                compatible(z, a, graph, ext, root)
                and compatible(z, b, graph, ext, root)
                for z in cycle
                if z not in (a, b)
            )


def check_clean(graph, c):
    if not nx.is_connected(graph):
        return
    if any(len(cy) in (4, 8) for cy in nx.simple_cycles(graph, length_bound=8)):
        return
    for roots in combinations(graph, 3):
        ordinary = set(graph) - set(roots)
        if any(graph.degree(v) < 2 for v in ordinary):
            continue
        marks = [v for v in ordinary if graph.degree(v) == 2]
        if any(
            len(p) in (3, 7)
            for u, v in combinations(marks, 2)
            for p in paths(graph, u, v)
        ):
            continue
        cap = graph.copy()
        cap.add_edges_from((-1, u) for u in roots)
        if not nx.is_biconnected(cap):
            continue
        c["clean"] += 1
        value = 0
        for u, v in combinations(roots, 2):
            lengths = {len(p) - 1 for p in paths(graph, u, v)}
            value = gcd(value, *(n - min(lengths) for n in lengths))
        if value not in (1, 2):
            assert nx.is_tree(graph)
            c["trees"] += 1
        else:
            c["flexible"] += 1


def check_windows(k, counts):
    # Bit j represents j-k. Translating a menu does not affect the test.
    whole = (1 << (2 * k + 1)) - 1
    evens = sum(1 << (k + j) for j in range(-k, k + 1) if j % 2 == 0)
    menus = []
    for bits in range(1, 1 << k):
        menu = [0] + [j + 1 for j in range(k) if (bits >> j) & 1]
        if gcd(*menu) in (1, 2):
            menus.append(menu)
    for state in range(1, whole + 1):
        if not state & (1 << k) or state & evens == evens:
            continue
        # Every possible unfilled state, even one the construction never reaches.
        for menu in menus:
            counts["state_menu_pairs"] += 1
            totals = 0
            for a in menu:
                totals |= state << a
            assert any(((totals >> a) & whole) != state for a in menu)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("These checks require assertions.")
    counts = Counter()
    for g in nx.graph_atlas_g():
        if len(g) >= 3:
            check_weighted(g, counts)
            check_clean(g, counts)
    for k in range(2, 8):
        check_windows(k, counts)
    print(nx.__version__, counts)
