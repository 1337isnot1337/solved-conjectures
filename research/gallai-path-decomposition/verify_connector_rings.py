#!/usr/bin/env python3
"""Compare the exact ring and bridge-tree formulas with global exact covers."""
from functools import cache
from itertools import combinations
from random import Random

from verify_treewidth_dp import direct


def local_costs(n, edges, left, right):
    edges = list(edges) + [(left, n), (right, n + 1)]
    adjacent = [[] for _ in range(n + 2)]
    for i, (u, v) in enumerate(edges):
        adjacent[u].append((v, i))
        adjacent[v].append((u, i))
    paths = {}

    def walk(v, vertices, mask):
        if mask:
            paths[mask] = vertices
        for w, i in adjacent[v]:
            if not vertices & (1 << w):
                walk(w, vertices | (1 << w), mask | (1 << i))

    for v in range(n + 2):
        walk(v, 1 << v, 0)
    stubs = 3 << (len(edges) - 2)
    lmask = 1 << (len(edges) - 2)
    rmask = 1 << (len(edges) - 1)
    full = (1 << len(edges)) - 1
    anchored = [[p for p in paths if p & (1 << i)] for i in range(len(edges))]
    inf = len(edges) + 1

    @cache
    def cover(rest, separate=False):
        if not rest:
            return 0
        first = (rest & -rest).bit_length() - 1
        return min((1 + cover(rest ^ p, separate) for p in anchored[first]
                    if p & rest == p and (not separate or p & stubs != stubs)),
                   default=inf)

    good = min((2 + cover(full ^ a ^ b)
                for a, va in paths.items() if a & stubs == lmask
                for b, vb in paths.items() if b & stubs == rmask and not va & vb),
               default=inf)
    return cover(full), cover(full, True), good


def plant(rng, n):
    edges = {(rng.randrange(v), v) for v in range(1, n)}
    if rng.random() < 0.3:
        options = sorted(set(combinations(range(n), 2)) - edges)
        if options:
            edges.add(rng.choice(options))
    return n, tuple(sorted(edges)), rng.randrange(n), rng.randrange(n)


def ring(pieces):
    full, offsets, costs = [], [], []
    offset = 0
    for n, edges, left, right in pieces:
        offsets.append(offset)
        full.extend((offset + u, offset + v) for u, v in edges)
        costs.append(local_costs(n, edges, left, right))
        offset += n
    for i, (_, _, _, right) in enumerate(pieces):
        j = (i + 1) % len(pieces)
        edge = tuple(sorted((offsets[i] + right, offsets[j] + pieces[j][2])))
        if edge in full:
            return
        full.append(edge)

    d = min(min(g - a for a, _, g in costs),
            min(s - a + t - b for (a, s, _), (b, t, _) in combinations(costs, 2)))
    assert 0 <= d <= 2
    assert direct(full)[0] == sum(a for a, _, _ in costs) - len(pieces) + d
    return d


def tree(rng, pieces):
    r = len(pieces)
    ports = [[] for _ in pieces]
    full, offsets = [], []
    offset = 0
    for n, edges, _, _ in pieces:
        offsets.append(offset)
        full.extend((offset + u, offset + v) for u, v in edges)
        offset += n
    for i in range(1, r):
        j = rng.randrange(i)
        u, v = rng.randrange(pieces[i][0]), rng.randrange(pieces[j][0])
        ports[i].append(u)
        ports[j].append(v)
        full.append((offsets[i] + u, offsets[j] + v))
    expected = 1 - r
    for (n, edges, _, _), port in zip(pieces, ports):
        augmented = list(edges) + [(u, n + i) for i, u in enumerate(port)]
        expected += direct(augmented)[0]
    assert direct(full)[0] == expected


def main():
    singleton = (1, (), 0, 0)
    singleton_leaf = (2, ((0, 1),), 0, 0)
    for k in range(3):
        assert ring([singleton_leaf] * k + [singleton] * (3 - k)) == 2 - k
    rng = Random(5837)
    deltas = [0, 0, 0]
    attempts = 0
    while sum(deltas) < 1350:
        r = rng.randrange(2, 6)
        pieces = [plant(rng, rng.randrange(1, 5)) for _ in range(r)]
        if sum(len(p[1]) for p in pieces) + r > 13:
            continue
        result = ring(pieces)
        if result is not None:
            deltas[result] += 1
        if attempts < 700:
            tree(rng, pieces)
            attempts += 1
    for _ in range(300):
        n, edges, _, _ = plant(rng, rng.randrange(2, 6))
        u, v = rng.sample(range(n), 2)
        _, sep, clean = local_costs(n, edges, u, v)
        for length in (2, 3, 4):
            seq = [u, *range(n, n + length - 1), v]
            added = list(zip(seq, seq[1:]))
            assert direct(list(edges) + added)[0] == min(sep, clean - 1)

    # Verify the size comparison in the local low-degree reductions on
    # connected host fixtures; the proof constructs it for every input.
    for _ in range(250):
        n, edges, _, _ = plant(rng, rng.randrange(3, 7))
        base = direct(edges)[0]
        u, v = rng.choice(edges)
        ear = [(u, n), (v, n)]
        alternatives = (
            [(u, n+1), (v, n+1)],
            [(u, n+1)],
        )
        for added in alternatives:
            assert direct(list(edges) + ear + added)[0] <= base + 1
        for x, y in edges:
            if (x, y) != (u, v) and {x, y} & {u, v}:
                assert direct(list(edges) + ear + [(x,n+1),(y,n+1)])[0] <= base + 1
                break

    print("900 ear-length checks and 250 low-degree host fixtures passed")
    print(f"1350 ring fixtures by penalty {deltas}; 700 bridge-tree fixtures passed")


if __name__ == "__main__":
    main()
