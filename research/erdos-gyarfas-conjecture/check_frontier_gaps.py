"""Finite controls for FRONTIER-GAPS.md. Python 3.12 and NetworkX 3.5."""

from collections import Counter
from itertools import combinations

import networkx as nx


def route_unions(prefix=(), fresh=4):
    """Ordered route pairs up to renaming sites outside the base 0,1,2,3."""
    if len(prefix) == 6:
        yield (0, *prefix[:3], 3), (0, *prefix[3:], 3)
        return
    for x in (1, 2, *range(4, fresh+1)):
        if x not in prefix[3*(len(prefix)//3):]:
            yield from route_unions(prefix + (x,), max(fresh, x+1))


def local_links():
    counts = Counter()
    for paths in route_unions():
        counts["ordered unions"] += 1
        graph = nx.path_graph(4)
        for path in paths:
            nx.add_path(graph, path)
        if any(len(c) in (4, 8) for c in nx.simple_cycles(graph, length_bound=8)):
            continue
        assert nx.shortest_path_length(graph, 0, 3) == 3
        counts["eligible unions"] += 1
        left, right = paths
        assert any(left[i] == right[i] or graph.has_edge(left[i], right[i])
                   for i in (1, 3))
        for path in paths:
            jumps = [(i, x) for i, x in enumerate(path)
                     if i and nx.shortest_path_length(graph, 0, x) == i-1]
            j = jumps[0][0]
            a = max(i for i in range(j) if path[i] < 4)
            b = min(i for i in range(j, 5) if path[i] < 4)
            assert b-a == path[b]-path[a]+1 and path[b] > path[a]
            counts["ears"] += 1
        # One vertex occurring at two step numbers gives a new geodesic.
        for z in set(left).intersection(right) - set(range(4)):
            if left.index(z) != right.index(z):
                assert any(z in path and set(path[1:-1]).isdisjoint(range(4))
                           for path in nx.all_shortest_paths(graph, 0, 3))
                counts["geodesic replacements"] += 1
        fixed = left[1] == right[1] == 1
        if not fixed and not graph.has_edge(left[1], right[1]):
            continue
        outside = set(graph) - set(range(4))
        for k in range(2, len(outside)+1):
            for marked in combinations(outside, k):
                if any(set(marked).isdisjoint(path) for path in paths):
                    continue
                a, b = [next(i for i, x in enumerate(path) if x in marked)
                        for path in paths]
                z, w = left[a], right[b]
                if z == w:
                    continue
                allowed = set(range(4)) | set(left[:a+1]) | set(right[:b+1])
                assert allowed.intersection(marked) == {z, w}
                # Independent simple-path search, without prescribing the link.
                assert any(len(path) in (3, 5) for path in nx.all_simple_paths(
                    graph.subgraph(allowed), z, w, cutoff=4))
                counts[("fixed" if fixed else "clique", *sorted((a, b)))] += 1
    print("Local links", counts)


def shared_hub(power, q):
    graph = nx.cycle_graph(power+2)
    for i in range(0, power, 16):
        for t, length in ((i, 3), (i+7, 5)):
            for h in range(q):
                nx.add_path(graph, [t, *((t, h, d) for d in range(length-1)), "z"])
    return graph


def hub_checks():
    cases = cycles = routes = 0
    for power in (32, 64, 128, 256):
        for q in (1, 2, 3):
            graph = shared_hub(power, q)
            assert nx.is_biconnected(graph) and min(dict(graph.degree()).values()) == 2
            assert nx.diameter(graph) <= 18
            lengths = Counter(len(c) for c in nx.simple_cycles(graph))
            feet = power//8
            # Distinct feet allow both rim arcs. Equal feet allow neither.
            expected = 1 + feet*(feet-1)*q*q + feet*q*(q-1)//2
            assert lengths.total() == expected
            assert all(n & (n-1) for n in lengths)
            assert min(n for n in lengths if n % 2 == 0 and n > power) == power+2
            cases += 1
            cycles += expected
            for i in range(0, power, 16):
                assert nx.shortest_path_length(graph, i, i+7) == 7
                paths = [a for a in nx.all_simple_paths(graph, i, i+7, cutoff=8)
                         if len(a) == 9]
                assert len(paths) == q*q and all(a[3] == "z" for a in paths)
                if q > 1:
                    assert set.intersection(*(set(a[1:-1]) for a in paths)) == {"z"}
                routes += len(paths)
    print(f"Shared hub: {cases} graphs, {cycles} cycles, {routes} exact routes")


if __name__ == "__main__":
    local_links()
    hub_checks()
