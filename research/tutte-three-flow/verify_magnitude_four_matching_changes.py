"""Check the physical matching construction and perturbed signings. Requires NetworkX."""

from collections import defaultdict, deque
from itertools import combinations
from random import Random

import networkx as nx


def build_graph(r):
    graph = nx.Graph()
    outer = {}
    matching = set()
    centers = []
    for side in (0, 1):
        outer[side] = [(side, "outer", a, i, b)
                       for a in range(r) for i in range(4) for b in range(2)]
        nx.add_cycle(graph, outer[side])
        for a in range(r):
            center = (side, "center", a)
            for i in range(4):
                leaf = (side, "leaf", a, i)
                graph.add_edge(center, leaf)
                for group in (a, (a - 1) % r):
                    for b in (0, 1):
                        graph.add_edge(leaf, (1 - side, "outer", group, i, b))
                matching.add(frozenset((leaf, (1 - side, "outer", a, i, 0))))
    for a in range(r):
        center_pair = ((0, "center", a), (1, "center", a))
        graph.add_edge(*center_pair)
        centers.append(center_pair)
        matching.add(frozenset(center_pair))
    for u, v in zip(outer[0], outer[1]):
        graph.add_edge(u, v)
        if u[-1] == 1:
            matching.add(frozenset((u, v)))
    assert len(graph) == 26 * r and all(d == 5 for _, d in graph.degree())
    assert nx.is_perfect_matching(graph, [tuple(e) for e in matching])
    return graph, centers


def six_paths(edges, neighbors, source, sink):
    """Unit undirected edge capacities between two disjoint pairs of sites."""
    flow = [0] * len(edges)
    for _ in range(6):
        prev = {u: None for u in source}
        queue = deque(source)
        while queue and not any(v in prev for v in sink):
            u = queue.popleft()
            for v, e, direction in neighbors[u]:
                if v not in prev and direction * flow[e] < 1:
                    prev[v] = (u, e, direction)
                    queue.append(v)
        v = next((v for v in sink if v in prev), None)
        if v is None:
            return False
        while prev[v] is not None:
            u, e, direction = prev[v]
            flow[e] += direction
            v = u
    return True


def check_cuts(graph):
    graph = nx.convert_node_labels_to_integers(graph)
    edges = list(graph.edges())
    neighbors = defaultdict(list)
    for e, (u, v) in enumerate(edges):
        neighbors[u].append((v, e, 1))
        neighbors[v].append((u, e, -1))
    cases = 0
    for left, right in combinations(edges, 2):
        if set(left).isdisjoint(right):
            assert six_paths(edges, neighbors, left, right)
            cases += 1
    return cases


def minimum_clean_large_pairs(graph, centers, changed):
    signs = {v: v[0] ^ int(v in changed) for v in graph}
    clean_centers = set()
    for u, v in centers:
        star = {u, v} | set(graph[u]) | set(graph[v])
        touched = star | {w for x in star if x[1] == "leaf" for w in graph[x]}
        if changed.isdisjoint(touched):
            clean_centers.add(frozenset((u, v)))

    component_id = {}
    network = nx.DiGraph()
    component_count = [0, 0]
    for side in (0, 1):
        induced = graph.subgraph(v for v in graph if signs[v] == side)
        for vertices in nx.connected_components(induced):
            internal = induced.subgraph(vertices).number_of_edges()
            if internal > len(vertices):
                return None
            if internal == len(vertices):
                continue
            node = (side, component_count[side])
            component_count[side] += 1
            network.add_node(node, demand=2 * side - 1)
            for v in vertices:
                component_id[v] = node
    assert component_count[0] == component_count[1]
    for u, v in graph.edges():
        if u not in component_id or v not in component_id or signs[u] == signs[v]:
            continue
        a, b = sorted((component_id[u], component_id[v]))
        cost = int(frozenset((u, v)) in clean_centers)
        if not network.has_edge(a, b) or cost < network[a][b]["weight"]:
            network.add_edge(a, b, capacity=1, weight=cost)
    try:
        return nx.network_simplex(network)[0]
    except nx.NetworkXUnfeasible:
        return None


def main():
    graph, centers = build_graph(2)
    cases = check_cuts(graph)
    assert minimum_clean_large_pairs(graph, centers, set()) == 2
    r = 12
    graph, centers = build_graph(r)
    rng = Random(375)
    sides = [[v for v in graph if v[0] == side] for side in (0, 1)]
    trials = [set()]
    for size in (1, 2):
        for _ in range(400):
            trials.append(set(rng.sample(sides[0], size) + rng.sample(sides[1], size)))
    feasible = 0
    for changed in trials:
        cost = minimum_clean_large_pairs(graph, centers, changed)
        if cost is not None:
            assert 2 * cost >= 2 * r - 5 * len(changed)
            feasible += 1
    assert feasible > 1
    print(f"{cases} independent two-edge shore tests; {len(trials)} signings, "
          f"{feasible} with a full flow; all lower bounds verified.")


if __name__ == "__main__":
    main()
