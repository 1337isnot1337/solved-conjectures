"""Exact minimax for special edges of two- and three-row cylinders."""

from itertools import pairwise

import networkx as nx


def guaranteed(graph, marks):
    """Min over edge signings of max mark count on a balanced cycle."""
    # A bad signing at threshold k must have dot product one with each
    # cycle vector scoring >= k. Eliminate those equations in score order.
    edge_index = {frozenset(e): i for i, e in enumerate(graph.edges, 1)}
    special = sum(1 << edge_index[m] for m in marks)
    rows = [[] for _ in range(len(marks) + 1)]
    for cycle in nx.simple_cycles(graph):
        mask = sum(1 << edge_index[frozenset(e)] for e in pairwise(cycle + cycle[:1]))
        rows[(mask & special).bit_count()].append(mask | 1)
    basis = {}
    for score in reversed(range(len(rows))):
        for row in rows[score]:
            while row > 1:
                pivot = row.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
            if row == 1:
                return score, sum(map(len, rows))
    raise AssertionError("Some signing has no balanced cycle")


def cylinder(n, width):
    graph = nx.cartesian_product(nx.cycle_graph(n), nx.path_graph(width))
    marks = {frozenset(((i, 0), (i, 1))) for i in range(n)}
    graph.remove_edge((n - 1, 0), (0, 0))
    return graph, marks


def check_certificate():
    # A six-column witness fits around any internal pair of columns.
    host, _ = cylinder(8, 3)
    patch = host.subgraph((i, j) for i in range(1, 7) for j in range(3))
    cycle = [(3, 0), (3, 1), (4, 1), (4, 0)]
    assert all(patch.has_edge(u, v) for u, v in pairwise(cycle + cycle[:1]))
    for v in cycle:
        neighbors = set(host[v])
        assert neighbors == set(patch[v])
        reduced = patch.copy()
        reduced.remove_node(v)
        assert any(neighbors <= b for b in nx.biconnected_components(reduced))
    return patch.number_of_edges()


if __name__ == "__main__":
    print("certificate edges", check_certificate())
    for n in range(4, 10):
        for width in (2, 3):
            score, count = guaranteed(*cylinder(n, width))
            expected = 2 if width == 2 else 2 * ((n - 1) // 2)
            assert score == expected
            print(n, width, score, count, flush=True)
