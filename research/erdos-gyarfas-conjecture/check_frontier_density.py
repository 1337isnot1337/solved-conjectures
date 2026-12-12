"""Controls for FRONTIER-DENSITY.md. Python 3.12, NetworkX 3.5."""

from collections import Counter
from itertools import combinations

import networkx as nx


def edge(u, v):
    return min(u, v), max(u, v)


def cycle_edges(cycle):
    return {edge(u, v) for u, v in zip(cycle, cycle[1:] + cycle[:1])}


def binary_averages():
    """Enumerate irredundant covers, including shared and crossing closures."""
    ends = range(6)
    spans = [(a, b) for a, b in combinations(ends, 2) if b-a >= 2]
    counts = Counter()
    for k in range(1, len(spans)+1):
        for chosen in combinations(spans, k):
            mult = Counter(j for a, b in chosen for j in range(a, b))
            if any(not any(mult[j] == 1 for j in range(a, b)) for a, b in chosen):
                continue
            assert max(mult.values()) <= 2
            counts["covers"] += 1
            rim = {(j, j+1) for j in mult}
            for mask in range(1 << k):
                graph = nx.Graph()
                graph.add_edges_from(rim)
                for i, (a, b) in enumerate(chosen):
                    nx.add_path(graph, [a, 6, b] if mask & (1 << i) else [a, b])
                counts["graphs"] += 1
                basis = [cycle_edges(c) for c in nx.cycle_basis(graph)]
                inclusion = Counter()
                for bits in range(1 << len(basis)):
                    active = set()
                    for i, edges in enumerate(basis):
                        if bits & (1 << i):
                            active ^= edges
                    inclusion.update(active)
                    subgraph = nx.Graph()
                    subgraph.add_edges_from(active)
                    used = 0
                    while subgraph.number_of_edges():
                        cycle = nx.find_cycle(subgraph)
                        used += any(edge(u, v) in rim for u, v in cycle)
                        subgraph.remove_edges_from(cycle)
                    assert used <= 2*k
                    counts["vectors"] += 1
                assert all(2*inclusion[edge(u, v)] == 1 << len(basis)
                           for u, v in graph.edges)
    print("Binary averaging", counts)


def rail(q, step):
    graph = nx.path_graph(q+2)
    graph.add_edge(0, q+1)
    for i in range(0, q, 4):
        nx.add_path(graph, [i, *((i, j) for j in range(2*step-1)), i+step])
    return graph


def examples():
    counts = Counter()
    for q in (8, 16, 32):
        length = 18*q*q
        for step in (1, 2):
            piece = rail(q, step)
            local = Counter(map(len, nx.simple_cycles(piece)))
            assert all(n & (n-1) for n in local)
            assert local.total() == q//4 + 2**(q//4)
            lengths = {len(p)-1 for p in nx.all_simple_paths(piece, 0, q+1)}
            assert lengths == {1} | {q+1+step*i for i in range(q//4+1)}
            counts["rail cycles"] += local.total()
            whole = nx.path_graph(length+1)
            start = 0
            chain = {0}
            for i in range(q):
                end = (i, "end") if i < q-1 else length
                names = {x: (i, x) for x in piece}
                names.update({0: start, q+1: end})
                whole.add_edges_from((names[x], names[y]) for x, y in piece.edges)
                start = end
                chain = {x+y for x in chain for y in lengths}
            other = {length}
            if step == 2:
                for i in range(6, length+1, 6):
                    nx.add_path(whole, [0, ("in", i), ("out", i), i])
                    other.add(3+length-i)
                # Deleting the common terminal leaves a tree on this side.
                spoke_cycles = {3+i for i in range(6, length+1, 6)}
                spoke_cycles |= {6+i for i in range(6, length, 6)}
                assert all(n & (n-1) for n in spoke_cycles)
            crossing = {x+y for x in chain for y in other}
            assert all(n & (n-1) for n in crossing)
            assert 19*q*q+q in crossing
            assert min(dict(whole.degree()).values()) == 2 and nx.is_biconnected(whole)
            distances = nx.single_source_shortest_path_length(whole, 0)
            if step == 2:
                assert max(distances.values()) <= 2*q+5
            else:
                assert distances[length//2] == length//2
                assert max(distances[x] for x in whole if isinstance(x, tuple)) <= 2*q+5
            counts["graphs"] += 1
            counts["distinct crossing lengths per graph"] += len(crossing)
    print("Obstructions", counts)


if __name__ == "__main__":
    binary_averages()
    examples()
