"""Finite checks for FRONTIER-RETURNS.md. Run with Python 3.12 and NetworkX 3.5."""

from collections import Counter
from itertools import combinations, product

import networkx as nx


def rails(contacts):
    """A geodesic candidate, one exterior path and all the specified contacts."""
    graph = nx.Graph()
    rows = [(x,) if isinstance(x, int) else x for x in contacts]
    positions = [j for row in rows for j in row]
    nx.add_path(graph, range(min(positions), max(positions) + 1))
    nx.add_path(graph, [('w', i) for i in range(len(rows))])
    for i, row in enumerate(rows):
        graph.add_edges_from((('w', i), p) for p in row)
    return graph


def outcome(contacts):
    graph = rails(contacts)
    positions = [v for v in graph if isinstance(v, int)]
    left, right = min(positions), max(positions)
    if nx.shortest_path_length(graph, left, right) < right - left:
        return "shortcut"
    if any(len(c) in (4, 8) for c in nx.simple_cycles(graph, length_bound=8)):
        return "dyadic"
    return "survives"


def local_checks():
    results = Counter()
    for steps in product((-3, -2, -1, 1, 2, 3), repeat=3):
        positions = [0]
        for step in steps:
            positions.append(positions[-1] + step)
        results[outcome(positions)] += 1
    assert results["survives"] == 0
    print("Three nonzero steps", results)

    possible = []
    for b, c in product(range(-3, 4), range(-6, 7)):
        if b and 1 <= abs(c - b) <= 3 and outcome([0, 0, b, c, c]) == "survives":
            assert c and not min(0, c) <= b <= max(0, c)
            possible.append((b, c))
    print("Two steps between triangle pairs before the bypass argument", possible)

    contacts = [(a, b) for a, b in product(range(5), repeat=2)
                if outcome([(0, 1), a, b]) == "survives"]
    assert contacts == [(3, 3)]
    for m in range(2, 6):
        for middle in product(range(4), repeat=m - 2):
            assert outcome([(0, 1), *middle, (2, 3)]) != "survives"
    graph = rails([(0, 1), 3, 3, 0, 0, (2, 3)])
    graph.remove_edge(('w', 2), ('w', 3))
    assert any(len(c) == 8 for c in nx.simple_cycles(graph, length_bound=8))
    print("Forced first contacts", contacts, "and opposite ends force an 8-cycle")


# Graph6 controls from oaustegard/experiments, erdos-gyarfas/note.html, rows 1-4.
GRAPHS = (
    'W??G?C??KCCBa?OCgO@O@C??O?IG??G?K`??CO?K@???C@@',
    'WK?Y?CAGK?G`?G??_?O_@????@WOO@O?C@O??OOK??O??D@',
    'W?GG?C??CO?FW?P?q??g@?_@A?GA??a?E?_??GAH?_??A?P',
    'W?O@??O@COO@O_O?c?@?`c??P?GGG?W?C@@??o?G@@??E?@',
)


def has_pair(graph, inside, cycle, first, second, colors):
    """Test the specified starts against the two colored targets by max flow."""
    net = nx.DiGraph()
    remaining = inside.difference(cycle)
    for vertex in remaining | {first, second}:
        for other in graph[vertex]:
            if other in remaining:
                net.add_edge(vertex, other)
            if other in colors:
                net.add_edge(vertex, colors[other])
    net.add_edges_from([(-3, first), (-3, second), (-2, -4), (-1, -4)])
    return nx.node_connectivity(net, -3, -4) >= 2


def check_cut(graph, inside, cycle, colors):
    t = len(cycle)
    missing = {0}
    for step in range(1, t // 2 + 1):
        if not any(has_pair(graph, inside, cycle, cycle[i], cycle[(i + step) % t],
                            colors) for i in range(t)):
            missing.update((step, t - step))
    assert 1 not in missing
    assert all((a - b) % t in missing for a in missing for b in missing)
    return {t - 2 * j for j in range(1, t // 2 + 1) if j not in missing}


def frontiers(graph, limit):
    count = Counter()
    for root in graph:
        distances = nx.single_source_shortest_path_length(graph, root)
        for h in range(2, max(distances.values()) + 1):
            inside = {x for x in graph if distances[x] < h}
            exits = {x for x in graph if distances[x] == h}
            if len(exits) < 2 or graph.subgraph(inside).number_of_edges() < len(inside):
                continue
            cycles = [c for c in nx.chordless_cycles(graph.subgraph(inside))
                      if all(any(exits.intersection(graph[u]) for u in piece)
                             for piece in nx.connected_components(
                                 graph.subgraph(inside.difference(c))))]
            cycle = min(cycles, key=len)
            for mask in range(1, 2 ** (len(exits) - 1)):
                if count.total() == limit:
                    return count
                colors = {v: -1 - ((mask >> j) & 1) for j, v in enumerate(sorted(exits))}
                assert check_cut(graph, inside, cycle, colors) & {1, 2, 4}
                count[len(cycle)] += 1
    return count


def graph_checks():
    graph = nx.heawood_graph()
    assert nx.node_connectivity(graph) == 3
    cycle = min(nx.chordless_cycles(graph), key=len)
    assert len(cycle) == 6
    colors = {v: -1 - (i % 2) for i, x in enumerate(cycle)
              for v in graph[x] if v not in cycle}
    assert len(colors) == 6
    assert check_cut(graph, set(cycle), cycle, colors) == {0, 4}
    print("Heawood alternating exits allow exactly 0 and 4")
    for i, code in enumerate(GRAPHS, 1):
        graph = nx.from_graph6_bytes(code.encode())
        assert len(graph) == 24 and all(graph.degree(v) == 3 for v in graph)
        assert nx.node_connectivity(graph) >= 2
        assert not any(len(c) in (4, 8) for c in nx.simple_cycles(graph, length_bound=8))
        exteriors = [set(graph).difference(c) for c in nx.chordless_cycles(graph)
                     if nx.is_connected(graph.subgraph(set(graph).difference(c)))]
        assert all(any({x, y} <= e for e in exteriors) for x, y in combinations(graph, 2))
        print(i, "connected exteriors", len(exteriors), "sampled cuts", frontiers(graph, 180))


if __name__ == "__main__":
    local_checks()
    graph_checks()
