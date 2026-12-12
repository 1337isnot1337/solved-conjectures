"""Small finite checks for VARIABLE-EXPANSION.md and its supplements.

Use Python 3.12 and NetworkX 3.7 without -O. These checks neither certify
the asymptotic inequalities nor perform a counterexample search.
"""

from collections import Counter
from itertools import combinations, product
from math import gcd

import networkx as nx


def check_terminals():
    """Enumerate paths in capped shores and test the rank/rotation step."""
    counts = Counter()
    for g in nx.graph_atlas_g():
        if len(g) < 3 or not nx.is_biconnected(g):
            continue
        counts["blocks"] += 1
        low = {x for x, d in g.degree if d < 3}
        for x, y in combinations(g, 2):
            if low - {x, y}:
                continue
            lengths = {len(p) - 1 for p in nx.all_simple_paths(g, x, y) if len(p) > 2}
            assert any(a + 1 in lengths or a + 2 in lengths for a in lengths)
            counts["capped pairs"] += 1
        for c in nx.chordless_cycles(g):
            outside = set(g) - set(c)
            if low.intersection(c) or len(outside) < 3 or not nx.is_connected(g.subgraph(outside)):
                continue
            for t in combinations(outside, 3):
                counts["atlas rank " + str(check_classes(g, c, t))] += 1

    # Rank two with alternating exits defeats the step in each orbit.
    g = nx.cycle_graph(6)
    g.add_edges_from((i, 6 + i % 2) for i in range(6))
    g.add_edges_from(product([6, 7], [8, 9, 10]))
    assert check_classes(g, list(range(6)), [8, 9, 10], obstructed=True) == 2
    g.add_edge(0, 8)
    assert check_classes(g, list(range(6)), [8, 9, 10]) == 3
    print("Terminal checks", dict(counts), "plus alternating exits and one extra exit")


def check_classes(g, c, t, obstructed=False):
    # Brute-force vertex sets of paths, truncated on reaching any target.
    exits = {}
    for x in c:
        h = g.subgraph((set(g) - set(c)) | {x})
        exits[x] = {frozenset(p) for p in nx.all_simple_paths(h, x, t)
                    if not set(p[:-1]).intersection(t)}
        assert exits[x]
    pairs = {(x, y) for x, y in combinations(c, 2)
             if any(a.isdisjoint(b) for a in exits[x] for b in exits[y])}
    assert pairs
    independent = pairs | {(y, x) for x, y in pairs}
    for x, y, z in product(c, repeat=3):
        if (x, y) not in independent and (y, z) not in independent:
            assert (x, z) not in independent
    three = any(a.isdisjoint(b | d) and b.isdisjoint(d)
                for x, y, z in combinations(c, 3)
                for a, b, d in product(exits[x], exits[y], exits[z]))
    step = (len(c) - 1) // 2
    works = any((x, c[(i + step) % len(c)]) in independent for i, x in enumerate(c))
    assert not three or works
    if obstructed:
        assert not works
    return 3 if three else 2



def check_tree(g, y, radius, cap):
    """Stress the tree algorithm independently of the expander lower bounds."""
    balls = {}
    covered = set()
    for x in [y] + sorted(g):
        if x not in covered:
            balls[x] = nx.single_source_shortest_path_length(g, x, cutoff=2 * radius)
            covered.update(balls[x])
    label = {x: min((z for z in balls if x in balls[z]), key=lambda z: balls[z][x])
             for x in g}
    depth, parent, trunk, entries = {}, {}, set(), []
    while len(depth) < len(g):
        if not depth:
            x, start = None, y
        else:
            _, x, start = min((depth[v], v, u) for v in depth for u in g[v] if u not in depth)
        center = label[start]
        part = g.subgraph(v for v in g if label[v] == center)
        tree = nx.bfs_tree(part, center).to_undirected()
        assert len(tree) == len(part)
        parent[start] = x
        depth[start] = 0 if x is None else depth[x] + 1
        entries.append(depth[start])
        order = [start]
        for v, u in nx.bfs_edges(tree, start):
            parent[u], depth[u] = v, depth[v] + 1
            order.append(u)
        trunk.add(start)
        while x is not None and x not in trunk:
            trunk.add(x)
            x = parent[x]
        sizes = Counter(order)
        for v in reversed(order):
            if sizes[v] > cap:
                trunk.add(v)
            if v != start:
                sizes[parent[v]] += sizes[v]
    assert entries == sorted(entries)
    assert all(abs(depth[x] - depth[z]) <= 8 * radius + 1 for x, z in g.edges)
    assert all(x == y or parent[x] in trunk for x in trunk)
    assert len(trunk) <= (4 * radius + 1) * (len(entries) + len(g) / cap)

    forest = nx.Graph()
    forest.add_nodes_from(set(g) - trunk)
    forest.add_edges_from((x, parent[x]) for x in forest if parent[x] not in trunk)
    clusters = list(nx.connected_components(forest))
    assert all(len(c) <= cap for c in clusters)
    idx = {x: i for i, c in enumerate(clusters) for x in c}
    aux = nx.Graph()
    aux.add_nodes_from(range(len(clusters)))
    for x, z in g.subgraph(forest).edges:
        if idx[x] != idx[z]:
            aux.add_edge(idx[x], idx[z], ends={idx[x]: x, idx[z]: z})

    # Test every prefix in a DFS tree using actual paths, including crossings
    # whose entry and departure are the same vertex in their cluster.
    tested, jumps = 0, []
    for component in nx.connected_components(aux):
        start = min(component)
        pending = [(start, [min(clusters[start])], None)]
        visited = set()
        while pending:
            i, prefix, previous = pending.pop()
            if i in visited:
                continue
            visited.add(i)
            tested += 1
            x = prefix[-1]
            path = prefix.copy()
            while path[-1] != y:
                path.append(parent[path[-1]])
            assert nx.is_simple_path(g, path)
            assert len(path) == len(prefix) + depth[x]
            if previous is not None:
                jumps.append(len(path) - previous)
                assert jumps[-1] <= (8 * radius + 2) * cap
            for j in aux[i]:
                if j not in visited:
                    edge = aux[i][j]["ends"]
                    walk = nx.shortest_path(forest, x, edge[i])
                    pending.append((j, prefix + walk[1:] + [edge[j]], len(path)))
    assert tested == len(clusters)
    return tested, len(jumps), sum(d < 0 for d in jumps)


def check_rigid():
    """No internal bad vertex, allowing two bad terminals in Lemma 1."""
    counts = Counter()
    for g in nx.graph_atlas_g():
        if len(g) < 3 or not nx.is_connected(g):
            continue
        if any(len(set(g[x]) & set(g[y])) > 1 for x, y in combinations(g, 2)):
            continue
        for x, y in combinations(g, 2):
            h = g.copy()
            h.add_edge(x, y)
            if not nx.is_biconnected(h):
                continue
            inside = set(g) - {x, y}
            b = {v for v in inside if g.degree(v) == 2}
            if any(len(b.intersection(g[v])) > 1 for v in inside):
                continue
            counts["eligible"] += 1
            lengths = {len(p) - 1 for p in nx.all_simple_paths(g, x, y)}
            if gcd(*(k - min(lengths) for k in lengths)) in (1, 2):
                continue
            assert b == inside
            if g.degree(x) == 1:
                assert max(lengths) <= 3
                counts["paths"] += 1
            else:
                assert lengths == {3} and g.degree(y) == g.degree(x)
                counts["parallel"] += 1
    assert counts["parallel"] > 0
    print("Rigid network checks", dict(counts))


def check_leaf_blocks():
    """Try every single edge loss in each connected atlas graph."""
    tests = new_leaves = sides = 0
    for g in nx.graph_atlas_g():
        if len(g) < 2 or not nx.is_connected(g):
            continue
        old = list(nx.biconnected_components(g))
        old_cut = set(nx.articulation_points(g))
        old_leaves = [b for b in old if len(b & old_cut) == 1]
        for v in old_cut:
            for side in nx.connected_components(g.subgraph(set(g) - {v})):
                sides += 1
                assert any(leaf - old_cut <= side for leaf in old_leaves)
        for u, v in list(g.edges):
            tests += 1
            g.remove_edge(u, v)
            blocks = list(nx.biconnected_components(g))
            cuts = set(nx.articulation_points(g))
            leaves = [b for b in blocks if len(b & cuts) == 1]
            assert sum(max(0, len(b & cuts) - 2) for b in blocks) <= len(leaves)
            assert len(leaves) <= len(old_leaves) + 2
            for leaf in leaves:
                if leaf not in old_leaves:
                    new_leaves += 1
                    assert (leaf - cuts) & {u, v}
            g.add_edge(u, v)
    print("Leaf block checks", tests, "edge losses,", new_leaves, "new leaves,",
          sides, "one-cut sides")


def check_model_returns():
    """Lift auxiliary circuits through actual label contacts on disjoint diamonds."""
    count = 0
    for d in range(2, 7):
        # Model 0 starts a primary diamond into model 1. On subsequent
        # links either direction and any of the three local exits can occur.
        for links in product(range(6), repeat=d - 1):
            g = nx.Graph()
            x, y = (0, 'x'), (0, 'y')
            root_labels = [(0, i) for i in range(3)]
            g.add_edges_from([(x, y), (x, root_labels[0]),
                              (y, root_labels[1]), (y, root_labels[2])])
            previous = (1, 0, 3)
            g.add_edge(x, previous)
            for i, link in enumerate(links, 1):
                j = (i + 1) % d
                first, second = (i, 'x'), (i, 'y')
                a, b = (i, i, link % 3), (j, i, 3)
                if link >= 3:
                    a, b = (j, i, link % 3), (i, i, 3)
                path = [a, first, b] if link % 3 == 0 else [a, second, first, b]
                if link >= 3:
                    path.reverse()
                assert previous[0] == path[0][0] and previous != path[0]
                nx.add_path(g, [previous, *path])
                previous = path[-1]
            leaves = {v for v, k in g.degree if k == 1}
            assert previous[0] == 0 and leaves == set(root_labels) | {previous}
            assert nx.is_tree(g) and {v for v, k in g.degree if k > 2} == {x, y}
            assert g.degree[x] == g.degree[y] == 3
            count += 1
    print("Model return checks", count, "oriented circuit and exit choices")


def check_incidence():
    """Join incidence cycles, including parallel pairs and shared skeletons."""
    patterns = residues = 0
    for g in range(1, 33):
        recurrent = set()
        x = 1 % g
        while x not in recurrent:
            recurrent.add(x)
            x = (2 * x) % g
        # Keep the periodic tail only.
        start = x
        recurrent = {start}
        while (x := (2 * x) % g) != start:
            recurrent.add(x)
        for a, b in product([1, 1 + g, 1 + 2 * g], repeat=2):
            for overlap in {1, min(a, b), (1 + min(a, b)) // 2}:
                # A distinct entry site for each incidence. Hubs have
                # disjoint labels and each is joined to exactly two sites.
                graph = nx.Graph()
                visits = {}
                for color, size in enumerate([a, b]):
                    for index in range(size):
                        piece = index if color == 0 or index < overlap else a + index
                        left, right = (color, index, 0), (color, index, 1)
                        graph.add_edge(left, (color, index))
                        graph.add_edge(right, (color, (index + 1) % size))
                        visits.setdefault(piece, []).append((left, right))
                for i, pairs in visits.items():
                    if i == 0:
                        (u, v), (w, z) = pairs
                        graph.add_edges_from([(u, z), (w, v)])
                    else:
                        graph.add_edges_from(pairs)
                assert len(graph) == 3 * (a + b)
                assert nx.is_connected(graph) and all(d == 2 for _, d in graph.degree)
                patterns += 1
            for x, y in product(range(g), repeat=2):
                if (x + y) % g in recurrent:
                    assert (2 * a * x + 2 * b * y) % g in recurrent
                    residues += 1
    print("Incidence checks", patterns, "patterns,", residues, "residue choices")


def check_weighted():
    """Seek actual integer certificates for every edge off a shortest pair."""
    blocks = roots = forced = 0
    for g in nx.graph_atlas_g():
        if len(g) < 4 or min(dict(g.degree).values()) < 3:
            continue
        if any(not nx.is_connected(g.subgraph(set(g) - set(pair)))
               for pair in combinations(g, 2)):
            continue
        blocks += 1
        masks = {tuple(sorted(edge)): 1 << i for i, edge in enumerate(g.edges)}
        for s, t in g.edges:
            roots += 1
            internal = sum(mask for edge, mask in masks.items() if s not in edge and t not in edge)
            paths = []
            for p in nx.all_simple_paths(g, s, t):
                if len(p) > 2:
                    vertices = sum(1 << v for v in p[1:-1])
                    edges = sum(masks[tuple(sorted(e))] for e in zip(p, p[1:]))
                    paths.append((vertices, edges))

            # For binary edge masks, the two masks (xor, intersection)
            # encode a pair's sum over the integers, retaining multiplicity.
            sums = set()
            best, required = 2 * len(g), 0
            for i, (a, x) in enumerate(paths):
                for b, y in paths[:i+1]:
                    sums.add((x ^ y, x & y))
                    if a & b:
                        continue
                    cost = (x | y).bit_count()
                    if cost < best:
                        best, required = cost, 0
                    if cost == best:
                        required |= internal & ~(x | y)
            assert 2 * required.bit_count() >= len(g) - 2
            forced += required.bit_count()
            certified = 0
            for xor, both in sums:
                bits = both & required & ~certified
                while bits:
                    bit = bits & -bits
                    bits -= bit
                    if (xor, both ^ bit) in sums:
                        certified |= bit
                if certified == required:
                    break
            assert certified == required
    print("Weighted checks", blocks, "graphs,", roots, "caps,", forced, "integer certificates")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_terminals()
    check_weighted()
    check_rigid()
    check_leaf_blocks()
    check_model_returns()
    check_incidence()
    graphs = [nx.random_regular_graph(3, 160, seed=i) for i in range(8)]
    graphs += [nx.path_graph(161), nx.barbell_graph(21, 110), nx.star_graph(159),
               nx.convert_node_labels_to_integers(nx.grid_2d_graph(12, 13))]
    checks = [check_tree(g, y, r, s) for g in graphs for y in [0, len(g) // 2]
              for r, s in [(1, 3), (2, 5), (3, 7)]]
    print(len(checks), "trees, totals for returns, jumps, negative jumps",
          tuple(map(sum, zip(*checks))))
