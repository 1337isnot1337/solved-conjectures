"""Build two native vacancy rows and check their occupancies and difference support."""

from collections import Counter, defaultdict, deque
from random import Random


def distances(adj, start):
    distance = {start: 0}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            if w not in distance:
                distance[w] = distance[v] + 1
                queue.append(w)
    return distance


def build(degree):
    rng = Random(808)
    # Native edges record the numbers owned at the FIRST end in A and B.
    edges = []
    P, N = set(), set()
    layers = [[t * degree + i for i in range(degree)] for t in range(6)]
    P.update(layers[0] + layers[1] + layers[2])
    N.update(layers[3] + layers[4] + layers[5])
    base = [(0, 3, 0, 0), (0, 4, 0, 2), (1, 3, 0, 2),
            (0, 5, 2, 0), (2, 3, 2, 0),
            (1, 4, 1, 0), (1, 4, 1, 0), (2, 5, 0, 1), (2, 5, 0, 1)]
    for i, j, a, b in base:
        ends = rng.sample(layers[j], degree)
        if i == j - 3 and i in (1, 2):
            # The parallel base wires must have disjoint lifted ends.
            used = {(v, w) for v, w, _, _ in edges if v in layers[i]}
            while any((v, w) in used for v, w in zip(layers[i], ends)):
                rng.shuffle(ends)
        edges.extend((v, w, a, 3 - b) for v, w in zip(layers[i], ends))

    n0 = 6 * degree
    c, u, a1, a2, d, v, b1, b2, s, r1, r2, r3, q, h = range(n0, n0 + 14)
    ports = [defaultdict(list), defaultdict(list)]
    for side, center, leaf, first, second in [(1, c, u, a1, a2), (0, d, v, b1, b2)]:
        for x, owned in [(leaf, 0), (first, 1), (second, 1)]:
            edges.append((x, center, owned, owned))
        deficit = [(leaf, 2), (first, 0), (first, 1), (second, 0), (second, 1)]
        for x, low in deficit:
            label = (0, low) if side == 1 else (low, 0)
            ports[side][label].append(x)
    edges.append((u, v, 3, 0))

    for x, side in [(r1, 0), (r2, 0), (r3, 1)]:
        edges.append((s, x, None, None))
        for low in (0, 1):
            label = (0, low) if side == 0 else (low, 0)
            ports[side][label].append(x)
    ports[1][(2, 0)].append(q)
    ports[0][(0, 2)].append(q)
    edges.append((q, h, 1, 1))
    for label in [(0, 0), (1, 0)]:
        ports[1][label].append(h)

    assert {k: len(a) for k, a in ports[0].items()} == {
        k: len(a) for k, a in ports[1].items()}
    # Replace pairwise disjoint wires; choose far-apart ones in this fixed lift.
    host = [set() for _ in range(n0)]
    for x, y, _, _ in edges[:9 * degree]:
        host[x].add(y)
        host[y].add(x)
    used_ends = set()
    near = [n0] * n0
    cut = set()
    for (a, b), xs in sorted(ports[0].items()):
        for left, right in zip(xs, ports[1][a, b]):
            candidates = [i for i, (x, y, ca, cb) in enumerate(edges[:9 * degree])
                          if (ca, cb) == (a, 3 - b) and x not in used_ends
                          and y not in used_ends]
            i = max(candidates, key=lambda i: min(near[t] for t in edges[i][:2]))
            x, y = edges[i][:2]
            cut.add(i)
            used_ends.update((x, y))
            for t in (x, y):
                for w, dist in distances(host, t).items():
                    near[w] = min(near[w], dist)
            edges.extend([(x, right, a, 3 - b), (left, y, a, 3 - b)])
    assert len(cut) == 10
    edges = [edge for i, edge in enumerate(edges) if i not in cut]
    # Bipartition of the native graph with two monochromatic edges.
    P.update((v, b1, b2, c, r1, r2, q))
    N.update((u, a1, a2, d, r3, s, h))
    return edges, P, N, s, u, v, q


def check(degree):
    edges, P, N, s, u, v, q = build(degree)
    n = len(P) + len(N)
    adj = [set() for _ in range(n)]
    for a, b, _, _ in edges:
        assert a != b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    assert len(distances(adj, s)) == n and all(len(row) == 3 for row in adj)
    assert len(P) == len(N) and P.isdisjoint(N)
    mono = [edge[:2] for edge in edges if (edge[0] in P) == (edge[1] in P)]
    assert len(mono) == 2 and sum(a in P for a, _ in mono) == 1
    # A connected graph is bridgeless iff every DFS subtree can reach above it
    # by a second edge. Here the direct small-instance deletion test suffices.
    for a, b, _, _ in edges:
        adj[a].remove(b)
        adj[b].remove(a)
        assert len(distances(adj, s)) == n
        adj[a].add(b)
        adj[b].add(a)

    gate_rows = []
    for col, vacancy in [(2, u), (3, v)]:
        owned = Counter()
        direct = [set() for _ in range(n)]
        for edge in edges:
            a, b, ca, cb = edge
            if s in (a, b):
                continue
            t = edge[col]
            owned[a] += t
            owned[b] += 3 - t
            if t:
                direct[b].add(a)
            if t < 3:
                direct[a].add(b)
        cap = [owned[x] + (x == vacancy) + 2 * (x in adj[s]) for x in range(n)]
        assert all(c in (2, 7) for x, c in enumerate(cap) if x != s)
        assert cap.count(7) == n // 2
        region = distances(direct, vacancy)
        assert len(region) == 4 and not {u, v} <= region.keys()
        gate_rows.append(cap)

    incoming, outgoing = Counter(), Counter()
    support = [set() for _ in range(n)]
    for a, b, ca, cb in edges:
        if ca == cb:
            continue
        tail, head = (a, b) if ca < cb else (b, a)
        weight = 4 if (a, b) == (u, v) else abs(ca - cb)
        outgoing[tail] += weight
        incoming[head] += weight
        support[a].add(b)
        support[b].add(a)
    pure = {x for x in range(n) if abs(outgoing[x] - incoming[x]) == 5}
    assert all(min(outgoing[x], incoming[x]) == 0 for x in pure)
    assert len(pure) == n - 4 and outgoing[q] == incoming[q] == 1
    assert pure == {x for x in range(n) if gate_rows[0][x] != gate_rows[1][x]}
    # Pure sites are forced all-or-none. Their induced support is connected.
    induced = [row & pure for row in support]
    assert set(distances(induced, u)) == pure
    assert all(not support[x] for x in set(range(n)) - pure - {q})
    bulk_wires = [edge for edge in edges if max(edge[:2]) < 6 * degree]
    for t in (2, 3, 4):
        zeros = sum((t * (3 - 2 * a) + (1 - t) * (3 - 2 * b)) % 5 == 0
                    for _, _, a, b in bulk_wires)
        assert zeros >= degree - 10
    k = len(pure) // 2
    assert sum(outgoing.values()) == 5 * k + 1
    print(f'{n} native sites, k={k}, exact fixed-sign distance={5*k}, '
          f'source-to-mark distance={min(distances(adj, s)[x] for x in (u,v))}')


if __name__ == '__main__':
    for degree in (12, 30, 80):
        check(degree)
