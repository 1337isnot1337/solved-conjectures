"""Verify parity completions and character collisions on quartic graphs of both parities."""

from collections import Counter, deque
from itertools import combinations, product
from random import Random


def normalize(v):
    scalar = next(x for x in v if x)
    return tuple(x * scalar % 3 for x in v)


def quartic_example():
    points = sorted({normalize(v) for v in product(range(3), repeat=4) if any(v)})
    index = {p: i for i, p in enumerate(points)}
    lines = set()
    for a, b in combinations(points, 2):
        if (a[0]*b[1] - a[1]*b[0] + a[2]*b[3] - a[3]*b[2]) % 3:
            continue
        others = [normalize(tuple((x + k*y) % 3 for x, y in zip(a, b))) for k in (1, 2)]
        lines.add(tuple(sorted(index[p] for p in [a, b, *others])))
    graph = [set() for _ in range(80)]
    assert len(points) == len(lines) == 40
    for v, line in enumerate(sorted(lines), len(points)):
        for u in line:
            graph[u].add(v)
            graph[v].add(u)
    assert all(len(row) == 4 for row in graph)
    return graph


def delete_last(graph):
    out = [row - {len(graph) - 1} for row in graph[:-1]]
    a, b, c, d = sorted(graph[-1])
    for u, v in ((a, b), (c, d)):
        out[u].add(v)
        out[v].add(u)
    return out


def edges(graph, sites):
    return [(u, v) for u in sorted(sites) for v in sorted(graph[u] & sites) if u < v]


def spanning_tree(graph, sites):
    first = min(sites)
    parent = {first: None}
    order = [first]
    for u in order:
        for v in sorted((graph[u] & sites) - parent.keys()):
            parent[v] = u
            order.append(v)
    assert len(order) == len(sites)
    return order, parent


def verify_characters(graph, removed):
    sites = set(range(len(graph))) - removed
    bank = edges(graph, sites)
    order, parent = spanning_tree(graph, sites)
    tree = {tuple(sorted((v, parent[v]))) for v in order[1:]}
    frequencies = {e: 0 for e in bank}
    excess = Counter()
    for i, e in enumerate(e for e in bank if e not in tree):
        bit = 1 << i
        frequencies[e] = bit
        for v in e:
            excess[v] ^= bit
    for v in reversed(order[1:]):
        frequencies[tuple(sorted((v, parent[v])))] = excess[v]
        excess[parent[v]] ^= excess[v]
    assert excess[order[0]] == 0
    singles = set(frequencies.values())
    assert 0 not in singles and len(singles) == len(bank)
    counts = Counter(frequencies[e] ^ frequencies[d] for e, d in combinations(bank, 2))
    tested = 0
    for e, d in combinations(bank, 2):
        if set(e).isdisjoint(d):
            value = frequencies[e] ^ frequencies[d]
            assert value and value not in singles and counts[value] == 1
            tested += 1
    return tested


def distances(graph, root):
    depth = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in graph[u] - depth.keys():
            depth[v] = depth[u] + 1
            queue.append(v)
    return depth


def complete(graph, pins, rng):
    outgoing = [set() for _ in graph]
    pinned = set(pins)
    seen = set()
    exception = min(pinned) if len(graph) % 2 else None
    for root in sorted(pinned):
        if root in seen:
            continue
        seen.add(root)
        order = [root]
        for u in order:
            for v in sorted((graph[u] & pinned) - seen):
                order.append(v)
                seen.add(v)
        for i, u in enumerate(order):
            earlier = set(order[:i]) & graph[u]
            assert len(earlier) <= 1
            target = (4 if pins[u] == -1 else 0) if u == exception else (1 if pins[u] == -1 else 3)
            new = sorted(graph[u] - earlier)
            rng.shuffle(new)
            needed = target - len(outgoing[u])
            assert 0 <= needed <= len(new)
            outgoing[u].update(new[:needed])
            for v in new[needed:]:
                outgoing[v].add(u)
    sites = set(range(len(graph))) - pinned
    order, parent = spanning_tree(graph, sites)
    tree = {tuple(sorted((u, parent[u]))) for u in order[1:]}
    for u, v in edges(graph, sites):
        if (u, v) not in tree:
            a, b = (u, v) if rng.randrange(2) else (v, u)
            outgoing[a].add(b)
    for u in reversed(order[1:]):
        v = parent[u]
        if len(outgoing[u]) % 2:
            outgoing[v].add(u)
        else:
            outgoing[u].add(v)
    for u, row in enumerate(graph):
        assert all((v in outgoing[u]) != (u in outgoing[v]) for v in row)
        leg = (4 - 2*len(outgoing[u])) % 3
        assert leg and (u not in pins or leg == pins[u] % 3)


if __name__ == '__main__':
    rng = Random(375)
    original = quartic_example()
    tests = completions = 0
    for graph in (original, delete_last(original)):
        for r in (range(len(graph)) if len(graph) % 2 else [None]):
            tests += verify_characters(graph, set() if r is None else {r})
        n = len(graph)
        dist = [distances(graph, u) for u in range(n)]
        # Check the deletion properties directly, including some pin sets that
        # do not come from two exterior sites in an ambient graph.
        for _ in range(12):
            chosen = []
            for _ in range(6):
                available = [v for v in range(n) if v not in chosen and
                             all(dist[u][v] >= 3 for u in chosen)]
                if not available:
                    break
                chosen.append(rng.choice(available))
            assert len(chosen) >= 4
            path = [rng.randrange(n)]
            while len(path) < 6:
                candidates = [v for v in graph[path[-1]] if v not in path and not graph[v].intersection(path[:-1])]
                assert candidates
                path.append(rng.choice(sorted(candidates)))
            for owners in (chosen, path):
                for signs in product((-1, 1), repeat=len(owners)):
                    complete(graph, dict(zip(owners, signs)), rng)
                    completions += 1
    print(f'{tests} disjoint pair Fourier coefficients are unique and distinct from linear terms')
    print(f'{completions} physical pinned orientations passed on 79- and 80-site quartic graphs')
