"""Finite sanity checks for the two-vertex argument. Not a proof for all orders."""
from collections import Counter, deque
from itertools import combinations, product

import networkx as nx


def nonempty_subsets(vertices):
    for size in range(1, len(vertices) + 1):
        yield from map(frozenset, combinations(vertices, size))


def local_moves():
    # Original triple type 0. One fixed column, one potential partner y.
    # The three positive entries take at most three distinct labels.
    rows = frozenset(range(3))
    counts = Counter()
    for b in product(range(1, 4), repeat=3):
        for partners in nonempty_subsets(rows):
            for pairs in [frozenset(), *nonempty_subsets(partners)]:
                if len({b[i] for i in pairs}) < len(pairs):
                    continue
                # At y the k-2 unchanged colors leave exactly two types.
                for free in combinations(range(5), 2):
                    if not all(b[i] in free for i in partners):
                        continue
                    outcome = {}
                    for x in partners:
                        c = next(t for t in free if t != b[x])
                        ends = pairs - {x}
                        if ends:
                            if len(ends) != 1 or c != b[next(iter(ends))]:
                                break
                            outcome[x] = "pair"
                        else:
                            # Re-hole at either surviving row. A changed
                            # column label requires a common partner there.
                            if any(c not in (0, b[u]) or (c and u not in partners)
                                   for u in rows - {x}):
                                break
                            outcome[x] = "switch" if c else "same"
                    else:
                        for x, result in outcome.items():
                            counts[result] += 1
                            if result == "switch":
                                assert pairs == {x} and partners == rows
                                assert len({b[i] for i in rows - {x}}) == 1
                            if result == "pair" and "switch" not in outcome.values():
                                assert pairs == partners and len(pairs) == 2
    return counts


def safe_slides(graph, hole, marks):
    start = (hole, marks)
    seen, todo = {start}, deque([start])
    while todo:
        v, a = todo.popleft()
        if len(a.intersection(graph[v])) != 1:
            return False
        for w in graph[v]:
            b = a - {w} | {v} if w in a else a
            step = w, b
            if step not in seen:
                seen.add(step)
                todo.append(step)
    return True


def two_cliques(graph):
    for side in nonempty_subsets(graph.nodes):
        rest = graph.nodes - side
        if rest and all(graph.has_edge(u, v)
                        for part in (side, rest) for u, v in combinations(part, 2)):
            return True
    return False


def graphs():
    counts = Counter()
    for graph in nx.graph_atlas_g():
        if len(graph) < 3 or not nx.is_connected(graph):
            continue
        counts["connected"] += 1
        valid = False
        for x, y in nx.non_edges(graph):
            marked = frozenset((x, y))
            for v in graph.nodes - marked:
                if safe_slides(graph, v, marked):
                    valid = True
                    break
            if valid:
                break
        if valid:
            counts["possible"] += 1
            if not two_cliques(graph):
                assert len(graph) == 5 and set(dict(graph.degree()).values()) == {2}
                counts["five-cycle"] += 1
    return counts


if __name__ == "__main__":
    print("Moves", local_moves())
    print("Graphs", graphs())

