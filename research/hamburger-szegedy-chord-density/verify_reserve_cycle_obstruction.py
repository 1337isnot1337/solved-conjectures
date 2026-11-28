#!/usr/bin/env python3
"""Check all color pairs in a small explicit product-of-dihedral-groups lift."""
from itertools import combinations


def components(adj, colors):
    labels = [-1] * len(adj)
    parts = []
    for v in range(len(adj)):
        if labels[v] >= 0:
            continue
        label = len(parts)
        queue = [v]
        labels[v] = label
        for x in queue:
            for c in colors:
                y = adj[x][c]
                if labels[y] < 0:
                    labels[y] = label
                    queue.append(y)
        parts.append(queue)
    return labels, parts


def fixture(r):
    M = 4
    pairs = list(combinations(range(M), 2))
    # The factor for the active pair (a,b) is D_{2r}, with
    # s_a=(0,1), s_b=(1,1), and everyone else acting trivially.
    # Track its reflection parity by binary coordinates a,b.
    initial = (0, (0,) * len(pairs))
    states = [initial]
    idx = {initial: 0}
    adj = []
    for mask, positions in states:
        row = []
        for i in range(M):
            x = list(positions)
            for j, (a, b) in enumerate(pairs):
                if i == b:
                    reflected = ((mask >> a) ^ (mask >> b)) & 1
                    x[j] = (x[j] + (1 if not reflected else -1)) % r
            nxt = (mask ^ (1 << i), tuple(x))
            if nxt not in idx:
                idx[nxt] = len(states)
                states.append(nxt)
            row.append(idx[nxt])
        adj.append(row)
    assert len(states) == (1 << M) * r ** len(pairs)
    for v, row in enumerate(adj):
        assert v not in row and len(set(row)) == M
        assert all(adj[u][i] == v for i, u in enumerate(row))
        two_steps = [adj[u][j] for i, u in enumerate(row) for j in range(M) if i != j]
        assert len(set(two_steps)) == M * (M-1)  # no C4
    tested = 0
    for P in pairs:
        reserve = tuple(i for i in range(M) if i not in P)
        labels, blocks = components(adj, P)
        _, reserve_cycles = components(adj, reserve)
        j = pairs.index(reserve)
        a, b = reserve
        for v, row in enumerate(adj):
            targets = [labels[row[c]] for c in reserve]
            assert labels[v] not in targets and len(set(targets)) == len(reserve)
        for block in blocks:
            assert len({(states[v][1][j], ((states[v][0] >> a) ^ (states[v][0] >> b)) & 1)
                        for v in block}) == 1
        for cycle in reserve_cycles:
            assert len({labels[v] for v in cycle}) >= 2*r
            tested += 1
    return len(states), tested


if __name__ == "__main__":
    n, c = fixture(3)
    print(f"Checked all six color pairs on {n:,} vertices and {c:,} reserve cycles")
