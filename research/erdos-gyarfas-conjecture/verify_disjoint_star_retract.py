#!/usr/bin/env python3
"""Exact finite Heawood base for the disjoint-star retract theorem."""
from itertools import combinations, product

HEAWOOD = tuple((i, 7 + (i + diff) % 7)
                for i in range(7) for diff in (0, 1, 3))


def expand(pairs, flips):
    adjacency = [[] for _ in range(14)]
    for u, v in HEAWOOD:
        adjacency[u].append(v)
        adjacency[v].append(u)
    next_vertex = 14
    leaves = {}
    expanded_edges = []
    for (u, v), flip in zip(pairs, flips):
        uv = (next_vertex, next_vertex + 1)
        vv = (next_vertex + 2, next_vertex + 3)
        next_vertex += 4
        for a, b, pair in ((u, v, uv), (v, u, vv)):
            rest = sorted(z for z in adjacency[a] if z != b)
            assert len(rest) == 2
            for z, leaf in zip(rest, pair):
                leaves[a, z] = leaf
                expanded_edges.append((a, leaf))
        expanded_edges.extend((uv[i], vv[i ^ flip]) for i in (0, 1))
    for u, v in HEAWOOD:
        if (u, v) not in pairs:
            expanded_edges.append((leaves.get((u, v), u), leaves.get((v, u), v)))
    return next_vertex, expanded_edges


def find_cycle(order, edges, length):
    neighbors = [set() for _ in range(order)]
    for u, v in edges:
        assert u != v and v not in neighbors[u]
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert sorted(map(len, neighbors)) == [2] * 4 + [3] * (order - 4)

    def search(path, used):
        u = path[-1]
        if len(path) == length:
            return path if path[0] in neighbors[u] else None
        for v in sorted(neighbors[u]):
            bit = 1 << v
            if v > path[0] and used & bit == 0:
                result = search(path + (v,), used | bit)
                if result is not None:
                    return result
        return None

    for root in range(order):
        candidate = search((root,), 1 << root)
        if candidate is not None:
            assert len(set(candidate)) == length
            assert all(v in neighbors[u] for u, v in zip(candidate, candidate[1:] + candidate[:1]))
            return candidate
    return None


def main():
    supports = [pair for pair in combinations(HEAWOOD, 2)
                if len(set(pair[0] + pair[1])) == 4]
    assert len(supports) == 168
    replayed = 0
    for pairs in supports:
        for flips in product((0, 1), repeat=2):
            order, edges = expand(pairs, flips)
            assert order == 22 and len(edges) == 31
            assert find_cycle(order, edges, 8) is not None, (pairs, flips)
            replayed += 1
    assert replayed == 672
    print(f"Heawood double expansions: {replayed} explicit 8-cycle witnesses")


if __name__ == "__main__":
    main()

