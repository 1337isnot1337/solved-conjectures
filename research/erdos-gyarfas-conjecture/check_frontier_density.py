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
    for i in range(1, q, 4):
        nx.add_path(graph, [i, *((i, j) for j in range(2*step-1)), i+step])
    return graph


def pieces(q, step):
    """Compressed ladder. Lengths stand for private paths in the graph."""
    ladder = nx.Graph()
    first, second = 6, 18*q
    for i in range(1, q+1):
        ladder.add_edge(i-1, i, cost=first)
        ladder.add_edge(1-i, -i, cost=second)
        if step == 2:
            ladder.add_edge(i, -i, cost=3)
    # Closing at a fresh vertex avoids enumerating exponentially many dead ends.
    closed = ladder.copy()
    closed.add_edge("cap", q, cost=0)
    closed.add_edge("cap", -q, cost=0)
    paths, cycles = Counter(), []
    for cycle in nx.simple_cycles(closed):
        length = nx.path_weight(closed, cycle+[cycle[0]], "cost")
        if "cap" in cycle:
            paths[length] += 1
        else:
            cycles.append(length)
    base = (first+second)*q
    expected = [base]
    if step == 2:
        expected += [3+i*(first+second) for i in range(q)]
    assert paths == Counter(expected)
    assert all(n % 3 == 0 for n in cycles)
    assert len(cycles) == (q*(q+1)//2 if step == 2 else 0)
    return ladder, set(paths), len(cycles)


def examples():
    counts = Counter()
    for q in (8, 16, 32):
        for step in (1, 2):
            piece = rail(q, step)
            local = Counter(map(len, nx.simple_cycles(piece)))
            assert all(n & (n-1) for n in local)
            assert local.total() == q//4 + 2**(q//4)
            lengths = {len(p)-1 for p in nx.all_simple_paths(piece, 0, q+1)}
            assert lengths == {1} | {q+1+step*i for i in range(q//4+1)}
            counts["rail cycles"] += local.total()
            ladder, other, count = pieces(q, step)
            counts["ladder cycles"] += count
            whole = nx.Graph()
            for x, y, length in ladder.edges(data="cost"):
                nx.add_path(whole, [x, *(("ladder", x, y, j) for j in range(length-1)), y])
            start = q
            chain = {2*(q+1)}
            for i in range(q):
                nx.add_path(whole, [start, ("link", i), (i, 0)])
                whole.add_edges_from(((i, x), (i, y)) for x, y in piece.edges)
                start = (i, q+1)
                chain = {x+y for x in chain for y in lengths}
            nx.add_path(whole, [start, ("link", q), -q])
            crossing = {x+y for x in chain for y in other}
            assert all(n & (n-1) for n in crossing)
            assert 19*q*q+9*q+2 in crossing
            assert set(dict(whole.degree()).values()) == {2, 3}
            assert nx.is_biconnected(whole)
            distances = nx.single_source_shortest_path_length(whole, q)
            if step == 2:
                assert max(distances.values()) <= 16*q+3
            else:
                assert distances[-q//2] >= 9*q*q
                assert max(distances[i, x] for i in range(q) for x in piece) <= 5*q+2
            counts["graphs"] += 1
            counts["crossing lengths summed over graphs"] += len(crossing)
    print("Obstructions", counts)


if __name__ == "__main__":
    binary_averages()
    examples()
