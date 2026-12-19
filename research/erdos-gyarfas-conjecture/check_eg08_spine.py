"""Finite controls for EG08-SPINE.md. Run with NetworkX 3.7."""

from collections import Counter
import sys

import networkx as nx


def runs(a=(0,)):
    yield a
    for jump in (-3, -2, 2, 3):
        x = a[-1] + jump
        if x not in a and all(abs(x - y) <= i + 3 for i, y in enumerate(reversed(a))):
            yield from runs(a + (x,))


def layers(t):
    graph = nx.Graph()
    rims = []
    left = None
    for i in range(t + 2):
        rim = [(i, j) for j in range(3 if i in (0, t + 1) else 6)]
        nx.add_cycle(graph, rim)
        if left:
            graph.add_edges_from(zip(left, rim[::2] if i <= t else rim, strict=True))
        left = rim if i == 0 else rim[1::2]
        rims.append(set(rim))
    assert nx.node_connectivity(graph) == 3
    assert not any(len(c) == 4 for c in nx.simple_cycles(graph, length_bound=4))
    return graph, rims


def changes(cycle, rims):
    count = 0
    for rim in rims:
        # Each visit enters via one matching edge and leaves via another.
        crossing = sum((u in rim) != (v in rim) for u, v in nx.utils.pairwise(cycle, cyclic=True))
        arc = len(rim.intersection(cycle)) - 1
        count += crossing == 2 and 2 * arc != len(rim)
    return count


def components(graph, deleted):
    return list(nx.connected_components(graph.subgraph(set(graph) - set(deleted))))


def relative_cycles(graph):
    """Test relative maximization for every candidate cycle and retained component."""
    candidates = [(set(c), components(graph, c)) for c in nx.chordless_cycles(graph)]
    good = [c for c, parts in candidates if len(parts) == 1]
    checked = 0
    for cycle in nx.simple_cycles(graph):
        for part in components(graph, cycle):
            assert any(part.isdisjoint(c) for c in good)
            checked += 1
    return checked


if __name__ == "__main__":
    lengths = Counter(map(len, runs()))
    assert max(lengths) <= 9
    print("contact runs", sorted(lengths.items()))
    for t in range(1, 5):
        graph, rims = layers(t)
        counts = Counter(changes(c, rims) for c in nx.simple_cycles(graph))
        assert max(counts) == 2
        print("internal layers", t, "cycles by changes", sorted(counts.items()))
    graphs = cases = 0
    for line in sys.stdin.buffer:
        graph = nx.from_graph6_bytes(line.strip())
        if nx.node_connectivity(graph) == 3 and not any(
            len(c) == 4 for c in nx.simple_cycles(graph, length_bound=4)
        ):
            assert set(dict(graph.degree()).values()) == {3}
            graphs += 1
            cases += relative_cycles(graph)
    print("cubic graphs", graphs, "relative cycle cases", cases)
