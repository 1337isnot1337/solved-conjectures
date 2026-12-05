#!/usr/bin/env python3
"""Exact obstruction to strict single-cycle zero elimination; not to 5-flows."""

from tensor_sections import enumerate_flows

EDGES = [(0, 4), (0, 9), (0, 11), (1, 2), (1, 6), (1, 9),
         (2, 10), (2, 8), (3, 7), (3, 6), (3, 5), (4, 6),
         (4, 11), (5, 8), (5, 7), (7, 10), (8, 9), (10, 11)]
FLOW = [2, 1, 2, 2, 2, 1, 1, 1, 3, 4, 3, 4, 3, 2, 1, 4, 3, 0]


def reachable(root, omitted, increment=None):
    adjacency = [[] for _ in range(12)]
    for i, (u, v) in enumerate(EDGES):
        if i == omitted:
            continue
        if increment is None or (FLOW[i] + increment) % 5:
            adjacency[u].append(v)
        if increment is None or (FLOW[i] - increment) % 5:
            adjacency[v].append(u)
    seen, queue = {root}, [root]
    for u in queue:
        for v in adjacency[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen


def main():
    divergence = [0] * 12
    for (u, v), x in zip(EDGES, FLOW):
        divergence[u] += x
        divergence[v] -= x
    assert all(d % 5 == 0 for d in divergence)
    assert all(sum(v in edge for edge in EDGES) == 3 for v in range(12))
    assert FLOW.count(0) == 1
    assert all(len(reachable(0, omitted)) == 12 for omitted in range(18))
    for increment in range(1, 5):
        for root, other in ((10, 11), (11, 10)):
            shore = reachable(root, 17, increment)
            assert other not in shore
            cut = [(i, x if u in shore else -x)
                   for i, ((u, v), x) in enumerate(zip(EDGES, FLOW))
                   if (u in shore) != (v in shore)]
            assert len(cut) == 6
            assert all(i == 17 or x % 5 == -increment % 5 for i, x in cut)
    certificate = next(enumerate_flows(12, EDGES))
    print('Bridgeless cubic control: one zero, no strict cycle augmentation.')
    print('All eight directed residual cuts have size six.')
    print('The graph itself has a nowhere-zero 5-flow:', certificate)


if __name__ == '__main__':
    main()
