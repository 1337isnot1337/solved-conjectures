#!/usr/bin/env python3
"""Exact certificate for a frozen, positive-deficiency pseudoforest bisection."""

from collections import deque

from tensor_sections import bisection_count, components, scalar


def graph():
    edges = []
    for offset in (0, 13):
        for base in (0, 3, 6, 9):
            edges.extend([(offset+base, offset+base+1),
                          (offset+base+1, offset+base+2),
                          (offset+base+2, offset+base)])
    for i in range(5):
        edges.extend([(i, 19+i % 3), (i, 22+i % 3),
                      (6+i % 3, 13+i), (9+i % 3, 13+i)])
    edges.extend([(5, 18), (5, 21), (5, 24), (8, 18), (11, 18)])
    edges.extend((12, 13+i) for i in range(5))
    edges.extend((i, 25) for i in range(5))
    edges.extend((i, 13+i) for i in range(6, 12))
    return edges


def five_paths(edges, target):
    """Generate five paths; the independent check below certifies them."""
    adjacency = [set() for _ in range(26)]
    capacity = {}
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
        capacity[u, v] = capacity[v, u] = 1

    def path(allowed):
        previous = {12: None}
        queue = deque([12])
        while queue and target not in previous:
            u = queue.popleft()
            for v in sorted(adjacency[u]):
                if v not in previous and allowed(u, v):
                    previous[v] = u
                    queue.append(v)
        assert target in previous
        result = [target]
        while result[-1] != 12:
            result.append(previous[result[-1]])
        return result[::-1]

    for _ in range(5):
        augment = path(lambda u, v: capacity[u, v] > 0)
        for u, v in zip(augment, augment[1:]):
            capacity[u, v] -= 1
            capacity[v, u] += 1
    used = {(u, v) for u, v in capacity if capacity[u, v] == 0}
    result = []
    for _ in range(5):
        found = path(lambda u, v: (u, v) in used)
        result.append(found)
        for u, v in zip(found, found[1:]):
            used.remove((u, v))
    return result


def verify_connectivity(edges):
    edge_set = {frozenset(edge) for edge in edges}
    for target in range(26):
        if target == 12:
            continue
        paths = five_paths(edges, target)
        assert len(paths) == 5
        occupied = set()
        for path in paths:
            assert path[0] == 12 and path[-1] == target
            assert len(path) == len(set(path))
            for u, v in zip(path, path[1:]):
                edge = frozenset((u, v))
                assert edge in edge_set and edge not in occupied
                occupied.add(edge)
    # Every proper cut separates the root from some target, and must cross
    # each of its five edge-disjoint paths. The root has degree five.


def pseudoforest(vertices, edges):
    return all(m <= len(vs) for vs, m in components(vertices, edges))


def main():
    edges = graph()
    edge_set = {frozenset(edge) for edge in edges}
    assert len(edges) == len(edge_set) == 65
    assert all(len(edge) == 2 for edge in edge_set)
    assert all(sum(v in edge for edge in edge_set) == 5 for v in range(26))
    verify_connectivity(edges)
    print('Verified simplicity, 5-regularity and 125 edge-disjoint-path certificates.')

    a, b = set(range(13)), set(range(13, 26))
    assert pseudoforest(a, edges) and pseudoforest(b, edges)
    assert sorted((len(vs), m) for vs, m in components(a, edges)) == [(1, 0)] + [(3, 3)]*4
    assert sorted((len(vs), m) for vs, m in components(b, edges)) == [(1, 0)] + [(3, 3)]*4
    assert frozenset((12, 25)) not in edge_set
    assert bisection_count(26, edges, a) == 0
    for u in a:
        for v in b:
            aa, bb = (a-{u}) | {v}, (b-{v}) | {u}
            assert not (pseudoforest(aa, edges) and pseudoforest(bb, edges))
    print('Verified deficiency one and failure of all 169 single-vertex exchanges.')

    repaired = (a-{0, 6}) | {13, 19}
    divergence = {v: 3 if v in repaired else -3 for v in range(26)}
    assert bisection_count(26, edges, repaired) == 64
    assert scalar(26, edges, divergence=divergence) == 64
    print('A simultaneous two-for-two exchange has 64 orientations, checked independently.')


if __name__ == '__main__':
    main()
