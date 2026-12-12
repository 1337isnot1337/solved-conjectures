#!/usr/bin/env python3
"""Finite checks for the two-sided cost bound. Uses NetworkX for the graph atlas."""

from collections import deque
from itertools import combinations, permutations, product
from random import Random

import networkx as nx


def next_paths():
    hosts = pairs = different = 0
    for graph in nx.graph_atlas_g():
        if len(graph) < 2 or not nx.is_connected(graph):
            continue
        hosts += 1
        bound = 3 * nx.diameter(graph) + 1
        for u, v in combinations(graph, 2):
            pairs += 1
            sizes = sorted({len(p) - 1 for p in nx.all_simple_paths(graph, u, v)})
            if len(sizes) > 1:
                different += 1
                assert sizes[1] <= bound
    return hosts, pairs, different


def test_strands(order, signs):
    """Arrange each strand as a physical path of four tips and protect one gap."""
    table = {
        (1, 1): "ABC",
        (1, -1): "CBA",
        (-1, 1): "ABC",
        (-1, -1): "ABC",
    }  # use central strand B at each step
    anchor = ("root", 0)
    rim = [anchor]
    for name, sign in zip(order, signs):
        rim += [(name, j) for j in range(4)[::sign]]
    end = ("root", 1)
    rim.append(end)
    graph = nx.Graph()
    nx.add_cycle(graph, rim)
    groups = len(order) // 3
    for group in range(groups):
        # Determine order again, since earlier exchanges can change it.
        walk = [anchor]
        prev = end
        while True:
            nxt, = (v for v in graph[walk[-1]] if v != prev)
            if nxt == anchor:
                break
            prev = walk[-1]
            walk.append(nxt)
        assert len(walk) == len(graph) and walk[-1] == end
        rails = [(v[0], 1 if v[1] == 0 else -1) for v in walk
                 if isinstance(v[0], int) and v[0] // 3 == group and v[1] in (0, 3)]
        assert len(rails) == 6
        (a, da), (b, db), (c, dc) = rails[::2]
        assert len({a, b, c}) == 3
        names = dict(zip("ABC", (a, b, c)))
        u, v, w = [names[x] for x in table[da * db, da * dc]]
        cols = list(range(4)[::da])
        for i, x in enumerate((u, w)):
            pair = cols[2*i:2*i+2]
            for rail in (v, x):
                graph.remove_edge((rail, pair[0]), (rail, pair[1]))
            for j in pair:
                center = ("center", group, j)
                graph.add_edge((v, j), center)
                graph.add_edge((x, j), center)
        assert graph.has_edge(anchor, end) and nx.is_connected(graph)
        assert all(d == 2 for _, d in graph.degree)
        assert len(graph) == len(rim) + 4 * (group + 1)


def chains():
    count = 0
    for order in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            test_strands(order, signs)
            count += 1
    rng = Random(64009)
    for groups in range(2, 11):
        for _ in range(100):
            order = list(range(3 * groups))
            rng.shuffle(order)
            test_strands(order, [rng.choice((-1, 1)) for _ in order])
            count += 1
    return count


def resource_trees():
    rng = Random(296)
    checked = pieces = 0
    for _ in range(500):
        n = rng.randrange(3, 110)
        graph = nx.Graph()
        graph.add_edges_from((i, rng.randrange(i)) for i in range(1, n))
        for _ in range(n // 2):
            graph.add_edge(*rng.sample(range(n), 2))
        # Extra leaves stand for artificial outer endpoints or repeated true feet.
        true = rng.randrange(5, n + 4)
        tips = list(range(n, n + true + rng.randrange(n)))
        for v in tips:
            graph.add_edge(v, rng.randrange(n))
        delta = max(dict(graph.degree).values())
        # Simultaneous growth, with a common leaf order and connected cells.
        todo = deque(tips)
        parent = {v: None for v in tips}
        owner = {v: v for v in tips}
        distance = {v: 0 for v in tips}
        while todo:
            v = todo.popleft()
            for u in graph[v]:
                if u not in owner:
                    parent[u], owner[u], distance[u] = v, owner[v], 1 + distance[v]
                    todo.append(u)
        d = max(distance.values())
        tree = nx.Graph()
        cells = nx.utils.UnionFind(tips)
        for v, u in graph.edges:
            if cells[owner[v]] == cells[owner[u]]:
                continue
            cells.union(owner[v], owner[u])
            tree.add_edge(v, u)
            for x in (v, u):
                while parent[x] is not None:
                    tree.add_edge(x, parent[x])
                    x = parent[x]
        assert nx.is_tree(tree)
        assert set(tips) <= set(tree) and tree.size() <= (2*d + 1) * len(tips)
        targets = set(tips[:true])
        todo = deque(v for v in tree if v not in targets and tree.degree(v) == 1)
        while todo:
            v = todo.popleft()
            u, = tree[v]
            tree.remove_node(v)
            if u not in targets and tree.degree(u) == 1:
                todo.append(u)
        root = next(v for v in tree if v not in targets)
        kids = dict(nx.bfs_successors(tree, root))
        residual = {}
        used = set()
        for v in nx.dfs_postorder_nodes(tree, root):
            nodes = {v}
            for u in kids.get(v, []):
                nodes.update(residual[u])
            if len(nodes & targets) >= 5:
                assert len(nodes & targets) <= 4 * delta
                assert not (nodes & used) and nx.is_tree(tree.subgraph(nodes))
                used.update(nodes)
                nodes.clear()
                pieces += 1
            residual[v] = nodes
        assert len(targets - used) < 5 and targets - used == (targets & residual[root])
        checked += 1
    return checked, pieces


if __name__ == "__main__":
    print("Hosts, pairs, pairs with distinct lengths", next_paths())
    print("Strand systems", chains())
    print("Terminal trees and disjoint pieces", resource_trees())
