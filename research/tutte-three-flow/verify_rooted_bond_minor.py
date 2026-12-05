"""Construct the multigraph minor preserving bounded terminal edge failures."""

from collections import deque
from itertools import combinations


def smallest_source_shore(parts, edges, source, sink, width):
    """Return the inclusion-smallest minimum shore, or None above the budget."""
    residual = {part: {} for part in parts}
    for u, v in edges:
        a, b = parts[u], parts[v]
        if a != b:
            residual[a][b] = residual[a].get(b, 0) + 1
            residual[b][a] = residual[b].get(a, 0) + 1

    source, sink = parts[source], parts[sink]
    value = 0
    while value <= width:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            a = queue.popleft()
            for b, capacity in residual[a].items():
                if capacity > 0 and b not in parent:
                    parent[b] = a
                    queue.append(b)
        if sink not in parent:
            return frozenset(v for v, part in enumerate(parts) if part in parent)
        v = sink
        while v != source:
            u = parent[v]
            residual[u][v] -= 1
            residual[v][u] += 1
            v = u
        value += 1
    return None


def rooted_bonds(order, edges, source, sink, width):
    """Enumerate the original shores of all qualifying source–sink bonds."""
    if source == sink:
        return set()
    pending = [tuple(range(order))]
    seen = set()
    shores = set()
    while pending:
        parts = pending.pop()
        if parts in seen:
            continue
        seen.add(parts)
        shore = smallest_source_shore(parts, edges, source, sink, width)
        if shore is None:
            continue
        shores.add(shore)
        for u, v in edges:
            if (u in shore) == (v in shore):
                continue
            a, b = sorted((parts[u], parts[v]))
            if {a, b} == {parts[source], parts[sink]}:
                continue
            pending.append(tuple(a if part == b else part for part in parts))
    return shores


def component_labels(order, edges, absent):
    adjacency = [[] for _ in range(order)]
    for edge_id, (u, v) in enumerate(edges):
        if edge_id not in absent:
            adjacency[u].append(v)
            adjacency[v].append(u)
    labels = [-1] * order
    for root in range(order):
        if labels[root] != -1:
            continue
        labels[root] = root
        pending = [root]
        while pending:
            v = pending.pop()
            for w in adjacency[v]:
                if labels[w] == -1:
                    labels[w] = root
                    pending.append(w)
    return tuple(labels)


def terminal_minor(order, edges, terminals, width):
    """Return a contraction map and the original edge IDs retained in the minor.

    Inputs are a connected undirected multigraph on range(order), a sequence
    of distinct terminals, and a nonnegative failure budget. Parallel edges
    retain separate IDs. Terminals inseparable within the budget can coincide.
    """
    retained = set()
    for source, sink in zip(terminals, terminals[1:]):
        for shore in rooted_bonds(order, edges, source, sink, width):
            retained.update(j for j, (u, v) in enumerate(edges) if (u in shore) != (v in shore))
    labels = component_labels(order, edges, retained)
    renumber = {v: j for j, v in enumerate(sorted(set(labels)))}
    return tuple(renumber[v] for v in labels), tuple(sorted(retained))


def check_example(order, edges, terminals, width):
    physical_shores = []
    for mask in range(1, (1 << order) - 1):
        shore = frozenset(i for i in range(order) if mask & (1 << i))
        boundary = {j for j, (u, v) in enumerate(edges) if (u in shore) != (v in shore)}
        if len(boundary) <= width and len(set(component_labels(order, edges, boundary))) == 2:
            physical_shores.append(shore)
    for s, t in combinations(terminals, 2):
        expected = {shore for shore in physical_shores if s in shore and t not in shore}
        assert rooted_bonds(order, edges, s, t, width) == expected

    labels, retained = terminal_minor(order, edges, terminals, width)
    minor_edges = [(labels[edges[j][0]], labels[edges[j][1]]) for j in retained]
    assert all(u != v for u, v in minor_edges)
    tested = 0
    for size in range(min(width, len(edges)) + 1):
        for deleted in combinations(range(len(edges)), size):
            failed = set(deleted)
            before = component_labels(order, edges, failed)
            after = component_labels(max(labels) + 1, minor_edges,
                                     {j for j, edge_id in enumerate(retained) if edge_id in failed})
            for s, t in combinations(terminals, 2):
                assert (before[s] == before[t]) == (after[labels[s]] == after[labels[t]])
            tested += 1
    return tested


if __name__ == "__main__":
    examples = [
        (3, [(0, 1)] * 3 + [(1, 2), (1, 1)], (0, 1, 2), 2),
        (6, [(0, 1), (1, 5), (0, 2), (2, 3), (3, 5), (0, 4), (4, 5)], (0, 3, 5), 3),
        (8, [(i, i ^ bit) for i in range(8) for bit in (1, 2, 4) if i < (i ^ bit)], (0, 3, 7), 4),
    ]
    pairs = list(combinations(range(4), 2))
    for size in range(3, 7):
        for edges in combinations(pairs, size):
            if len(set(component_labels(4, edges, set()))) == 1:
                examples.append((4, edges, (0, 1, 2, 3), 3))
    comparisons = sum(check_example(*example) for example in examples)
    print(f"{len(examples)} multigraph inputs and {comparisons} labeled failure patterns passed")
