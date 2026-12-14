#!/usr/bin/env python3
"""Finite base-graph checks supporting the signed-suppression barrier."""

from itertools import combinations, product


def simple_cycles(adj, length):
    def visit(root, path):
        if len(path) == length:
            if root in adj[path[-1]] and path[1] < path[-1]:
                yield tuple(path)
            return
        for v in adj[path[-1]]:
            if v > root and v not in path:
                yield from visit(root, path + [v])

    for root in sorted(adj):
        yield from visit(root, [root])


def edge_set(cycle):
    return {tuple(sorted(edge)) for edge in zip(cycle, cycle[1:] + cycle[:1])}


def heawood():
    adj = {i: set() for i in range(14)}
    for j in range(7):
        for step in (0, 1, 3):
            u, v = (j + step) % 7, 7 + j
            adj[u].add(v)
            adj[v].add(u)
    cycles = [edge_set(c) for c in simple_cycles(adj, 8)]
    assert len(cycles) == 21
    edges = [(u, v) for u in range(7) for v in sorted(adj[u])]
    minimum = min(sum(not c.intersection(marked) for c in cycles)
                  for marked in combinations(edges, 3))
    assert minimum == 3
    print("Heawood: 21 simple 8-cycles; every triple of edges misses at least three.")


def theta():
    adj = {v: set(range(3, 6)) if v < 3 else set(range(3)) for v in range(6)}
    edges = [(u, v) for u in range(3) for v in range(3, 6)]
    cycles = [edge_set(c) for n in (4, 6) for c in simple_cycles(adj, n)]
    assert len(cycles) == 15
    outcomes = [0, 0, 0]
    for values in product((1, 3), repeat=9):
        length = dict(zip(edges, values))
        four = [c for c in cycles if sum(length[e] for e in c) % 4 == 0]
        for k in range(3):
            for marked in combinations(edges, k):
                if any(not c.intersection(marked) for c in four):
                    continue
                outcomes[k] += 1
                assert len(marked) == 2
                (a, d), (b, e) = marked
                assert a != b and d != e
                u = next(x for x in range(3) if x not in (a, b))
                v = next(y for y in range(3, 6) if y not in (d, e))
                arms = (length[u, v], length[u, d] + length[b, d] + length[b, v],
                        length[u, e] + length[a, e] + length[a, v])
                assert len({x % 4 for x in arms}) == 1
    assert outcomes[0] == outcomes[1] == 0
    print("Odd K3,3 patterns hitting all four-divisible circuits:", outcomes)


if __name__ == "__main__":
    heawood()
    theta()
