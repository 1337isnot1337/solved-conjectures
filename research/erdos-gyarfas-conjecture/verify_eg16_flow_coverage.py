"""Exact checks of the fixed-edge cycle law on cubic graphs in graph6 format."""

import argparse
from collections import Counter
from pathlib import Path

import networkx as nx


def key(u, v):
    return (u, v) if u < v else (v, u)


def component_counts(g):
    # All nonzero binary sums of fundamental cycles, then all components.
    basis = [
        {key(u, v) for u, v in zip(c, c[1:] + c[:1])}
        for c in nx.cycle_basis(g)
    ]
    assert len(basis) == g.size() - len(g) + 1
    counts = Counter()
    edges = set()
    for mask in range(1, 1 << len(basis)):
        edges ^= basis[(mask & -mask).bit_length() - 1]  # Gray code
        adj = {}
        for u, v in edges:
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
        while adj:
            v = next(iter(adj))
            c = []
            prev = None
            while v in adj:
                c.append(v)
                a, b = adj.pop(v)
                prev, v = v, b if prev == a else a
            assert v == c[0]
            counts[frozenset(key(u, v) for u, v in zip(c, c[1:] + c[:1]))] += 1
    return counts


def inspect_cycle(g, c):
    # Build the complement without changing g, label its attachments.
    on = {v for edge in c for v in edge}
    tails = {}
    adj = {}
    for u in on:
        for v in g[u]:
            e = key(u, v)
            if e in c:
                adj.setdefault(u, []).append(v)
            else:
                tails[u] = e
    unseen = set(g)
    parts = []
    chords = 0
    while unseen:
        todo = [unseen.pop()]
        feet = []
        while todo:
            v = todo.pop()
            if v in on:
                feet.append(v)
            for w in g[v]:
                if w in unseen and key(v, w) not in c:
                    unseen.remove(w)
                    todo.append(w)
        assert len(feet) >= 2
        if tails[feet[0]] == tails[feet[1]]:
            assert len(feet) == 2
            chords += 1
        parts.append(feet)
    return on, tails, adj, parts, chords


def check(g):
    assert all(d == 3 for _, d in g.degree()) and nx.is_biconnected(g)
    edges = sorted(key(u, v) for u, v in g.edges())
    flows = 1 << (g.size() - len(g))
    cycles = []
    for c, count in component_counts(g).items():
        on, tails, adj, parts, chords = inspect_cycle(g, c)
        assert count == 1 << (g.size() - len(g) - len(c) + len(parts))
        cycles.append((c, count, on, tails, adj, parts, chords))
    total = 0
    for e in edges:
        f, h, b, d = Counter(), Counter(), Counter(), Counter()
        weight = bound = 0
        for c, count, on, tails, adj, parts, chords in cycles:
            if e not in c:
                continue
            weight += count
            bound += (2 * len(parts) - chords - 1) * count
            x, y = e
            order = [y]
            while y != e[0]:
                u, v = adj[y]
                x, y = y, v if u == x else u
                order.append(y)
            assert set(order) == on
            ix = {v: i for i, v in enumerate(order)}
            for v in on:
                f[v] += count
            for edge in c:
                h[edge] += count
            for part in parts:
                for j, step in [(min(map(ix.get, part)), -1), (max(map(ix.get, part)), 1)]:
                    v = order[j]
                    b[v, tails[v]] += count
                    d[v, key(v, order[(j + step) % len(order)])] += count
        assert weight == flows
        assert all(x > 0 for x in f.values()) and len(f) == len(g)
        variation = 0
        for edge in edges:
            v, w = edge
            assert max(f[v], f[w]) <= 2 * h[edge] <= 2 * min(f[v], f[w])
            variation += abs(f[v] - f[w])
            for u in edge:
                assert 3 * h[edge] == 2 * f[u] - b[u, edge] + d[u, edge]
        assert variation <= bound
        total += len(edges)
    return len(edges), total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*")
    args = parser.parse_args()
    if args.files:
        graphs = (
            nx.from_graph6_bytes(line.strip())
            for path in args.files
            for line in path.read_bytes().splitlines() if line.strip()
        )
    else:
        graphs = (nx.complete_graph(4), nx.circular_ladder_graph(3),
                  nx.petersen_graph(), nx.heawood_graph(), nx.desargues_graph())
    n = marks = pairs = 0
    for g in graphs:
        if nx.is_biconnected(g):
            a, b = check(g)
            n += 1
            marks += a
            pairs += b
    print(f"Pass on {n} graphs, {marks} marked edges and {pairs} ordered edge pairs.")


if __name__ == "__main__":
    main()
