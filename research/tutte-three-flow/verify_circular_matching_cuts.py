"""Replay the signed circular constraints and the five-edge-connected ring."""
from collections import Counter
from itertools import combinations, product


def matchings(sites):
    if not sites:
        yield ()
        return
    x = sites[0]
    for y in sites[1:]:
        for m in matchings(tuple(v for v in sites if v not in (x, y))):
            yield ((x, y),) + m


def bipartite(edges, n):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    signs = {}
    for start in range(n):
        if start in signs:
            continue
        signs[start] = 1
        queue = [start]
        for u in queue:
            for v in adj[u]:
                if v not in signs:
                    signs[v] = -signs[u]
                    queue.append(v)
                elif signs[u] == signs[v]:
                    return False
    return True


def check_order(n):
    labels = tuple(range(n))
    ring = tuple((i, (i+1) % n) for i in labels)
    intervals = [tuple((i+j) % n for j in range(k)) for i in labels for k in range(1, n)]
    even = [part for part in intervals if 0 not in part and len(part) % 2 == 0]
    count = 0
    for mates in matchings(labels):
        small = []
        for choices in product((-1, 1), repeat=n//2):
            row = {x: sign for (x, y), sign in zip(mates, choices)}
            row.update({y: -row[x] for x, y in mates})
            if all(abs(sum(row[x] for x in part)) <= 2 for part in intervals):
                small.append(row)
        for mask in range(1 << len(even)):
            tight = [part for j, part in enumerate(even) if mask >> j & 1]
            brute = any(all(sum(row[x] for x in part) == 0 for part in tight) for row in small)
            found = False
            for offset in range(2):
                helper = ring[offset::2]
                equations = list(mates + helper)
                for part in tight:
                    ends = [x for e in helper if sum(x in part for x in e) == 1 for x in e if x in part]
                    assert len(ends) in (0, 2)
                    if ends:
                        equations.append(tuple(ends))
                found |= bipartite(equations, n)
            assert found == brute
            count += 1
    return count


def tournament(x, y):
    if min(x, y) < 2:
        return x < y
    return (y-x) % 3 == 1


def graph(r):
    ordinary, mates, tails, heads = [], [], [], []
    for i in range(8):
        for j in range(r):
            for step in (1, 2):
                k = (j+step) % r
                u, v = (i, j), (i, k)
                if tournament(j % 5, k % 5) == bool(i//2 % 2):
                    u, v = v, u
                if j == 0 and step == 1:
                    tails.append(u)
                    heads.append(v)
                else:
                    ordinary.append((u, v))
    ordinary.extend((u, heads[(i+1) % 8]) for i, u in enumerate(tails))
    for parity in range(2):
        for j in range(r):
            start = int(j >= r//2)
            for k in (start, start+2):
                mates.append(((parity+2*k, j), (parity+2*((k+1) % 4), j)))
    return ordinary, mates


def check_graph(r, small_cuts=False):
    ordinary, mates = graph(r)
    edges = ordinary + mates
    sites = Counter(x for e in edges for x in e)
    assert len(sites) == 8*r and set(sites.values()) == {5}
    assert len({frozenset(e) for e in edges}) == len(edges)
    out = Counter(u for u, v in ordinary)
    assert all(out[u]+out[v] == 4 and out[u] != 2 for u, v in mates)
    assert all((u-v) % 2 == 0 for (u, _), (v, _) in mates)
    for i in range(8):
        pair = {i, (i+1) % 8}
        assert sum((u in pair) != (v in pair) for (u, _), (v, _) in ordinary) == 2
    if not small_cuts:
        return
    # Two split copies cost at least six. For one split copy, seven-wire
    # bundles force every other copy of each parity to stay together.
    witnesses = set()
    for split in range(8):
        near = [(u, v) for u, v in edges if split in (u[0], v[0])]
        far = [(u, v) for u, v in edges if split not in (u[0], v[0])]
        for other in (False, True):
            outside = {v for v in sites if other and (v[0]-split) % 2}
            base = sum((u in outside) != (v in outside) for u, v in far)
            if base > 5:
                continue
            for k in range(1, 6):
                for chosen in combinations(range(r), k):
                    side = outside | {(split, j) for j in chosen}
                    width = base + sum((u in side) != (v in side) for u, v in near)
                    if width <= 5:
                        assert width == 5 and len(side) == 1
                        witnesses.update(side)
    assert len(witnesses) == 8*r
    for mask in range(1, 255):
        width = sum(((mask >> u) ^ (mask >> v)) & 1 for (u, _), (v, _) in edges)
        assert width >= 6


if __name__ == "__main__":
    print(f"{check_order(6)} exact circular signing tests")
    for r in (15, 25, 35):
        check_graph(r, small_cuts=(r == 15))
        print(f"{8*r} vertices; full matched lift; odd bead obstruction")
    print("120-site graph: all cuts of width at most five are singleton cuts.")
