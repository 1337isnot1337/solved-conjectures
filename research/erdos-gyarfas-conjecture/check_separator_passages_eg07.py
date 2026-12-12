"""Finite checks for SEPARATOR-PASSAGES-EG07.md. Python 3, standard library."""
from collections import Counter, deque
from itertools import combinations
from random import Random


def edge(u, v):
    return min(u, v), max(u, v)


def triangle(ports, edges):
    for i, j in combinations(range(3), 2):
        edges.add(edge(ports[i][j], ports[j][i]))
    return tuple(ports[i][i] for i in range(3))


def check_cuts(depth):
    edges = set()
    pieces = []

    def half(start, h):
        n = 3**h
        vs = range(start, start + n)
        if h:
            ports = triangle([half(start + i * (n // 3), h - 1) for i in range(3)], edges)
        else:
            ports = (start,) * 3
        pieces.append((vs, ports, h))
        return ports

    n = 2 * 3**depth
    edges.update(edge(u, v) for u, v in zip(half(0, depth), half(n // 2, depth)))
    graph = [[] for _ in range(n)]
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    assert all(len(row) == 3 for row in graph)
    expected = set()
    for vs, ports, h in pieces:
        cut = frozenset(edge(u, v) for u in vs for v in graph[u] if v not in vs)
        assert len(cut) == 3
        expected.add(cut)
        for source in ports:
            dist = {source: 0}
            queue = deque([source])
            while queue:
                u = queue.popleft()
                for v in graph[u]:
                    if v in vs and v not in dist:
                        dist[v] = dist[u] + 1
                        queue.append(v)
            assert len(dist) == len(vs)
            assert all(dist[u] == 2**h - 1 for u in ports if u != source)

    # Bit i of each edge label records membership in fundamental cycle i.
    # Triples orthogonal to every cycle are exactly the cuts of size three.
    order, parent = [0], {0: None}
    for u in order:
        for v in graph[u]:
            if v not in parent:
                order.append(v)
                parent[v] = u
    tree = {edge(v, parent[v]) for v in order[1:]}
    labels, incident = {}, [0] * n
    for i, (u, v) in enumerate(sorted(edges - tree)):
        labels[u, v] = 1 << i
        incident[u] ^= 1 << i
        incident[v] ^= 1 << i
    for v in reversed(order[1:]):
        labels[edge(v, parent[v])] = incident[v]
        incident[parent[v]] ^= incident[v]
    index = {bits: e for e, bits in labels.items()}
    assert 0 not in index and len(index) == len(edges)
    found = set()
    for a, b in combinations(index, 2):
        if a ^ b in index:
            found.add(frozenset((index[a], index[b], index[a ^ b])))
    assert found == expected
    return len(found)


def check_lift(seed, stats):
    # Each bottom piece is a triangle, a complete graph or K_3,3.
    # Use direct paths and actual independent changes of one or two.
    rng = Random(seed)
    edges = set()
    sides, ports = {}, {}
    h, p = 3, 3 + seed % 2

    def build(root, height):
        if height:
            parts = [build(root + (i,), height - 1) for i in range(3)]
            v = triangle(parts, edges)
            if len(root) == p:
                ports[root] = v
            return v
        n = rng.choice((3, 4, 5, 6))
        vertices = [root + (i,) for i in range(n)]
        for u, v in combinations(vertices, 2):
            if n != 6 or (u[-1] < 3 <= v[-1]):
                edges.add(edge(u, v))
        sides[root] = vertices
        return vertices[:3]

    def path(root, height, a, b, mode):
        if height:
            seq = [a, 3 - a - b, b]
            out = []
            for i, v in enumerate(seq):
                u = seq[i - 1] if i else v
                w = seq[i + 1] if i + 1 < len(seq) else v
                out += path(root + (v,), height - 1, u, w, mode)
            return out
        vs = sides[root]
        indices = [a]
        if len(vs) == 6:
            indices.append(3)
            if mode == "long" or (mode == "adjust" and root in raised):
                indices.extend([3 - a - b, 4])
        elif mode == "long":
            indices.extend(i for i in range(len(vs)) if i not in (a, b))
        elif mode == "adjust" and root in raised:
            indices.append(3 - a - b)
        return [vs[i] for i in indices + [b]]

    # Use a Hamiltonian cycle of the top Hanoi graph. Find a long chord
    # by its endpoints in this order, then test the two resulting cycles.
    build((), h + p)
    top, adj = {}, {v: [] for vs in sides.values() for v in vs}
    for u, v in edges:
        if u[:p] != v[:p]:
            top[u[:p], v[:p]] = u[p]
            top[v[:p], u[:p]] = v[p]
        else:
            adj[v].append(u)
            adj[u].append(v)
    raised = set()
    tour = []
    for i in range(3):
        for v in path((i,), h + p - 1, (i - 1) % 3, (i + 1) % 3, "long"):
            if not tour or v[:p] != tour[-1]:
                tour.append(v[:p])
    assert len(tour) == len(set(tour)) == 3**p
    i, j = next((i, j) for i, j in combinations(range(len(tour)), 2)
                if (tour[i], tour[j]) in top and 3**(p - 2) <= j - i <= 3**(p - 1))
    choices = [tour, tour[i:j + 1], tour[j:] + tour[:i + 1]]

    # Use the same spanning tree at a block for all pairs on the theta.
    reference = {}
    for v, ends in ports.items():
        root = ends[0]
        bfs, route = [root], {root: [root]}
        for u in bfs:
            for w in sorted(adj[u]):
                if w not in route:
                    bfs.append(w)
                    route[w] = route[u] + [w]
        for a, b in combinations(range(3), 2):
            x, y = (route[ends[i]] for i in (a, b))
            j = sum(left == right for left, right in zip(x, y))
            ref = x[j - 1:][::-1] + y[j:]
            reference[v, a, b] = ref
            reference[v, b, a] = ref[::-1]

    def transit(block, mode):
        a, b = pairs[block]
        if mode == "short":
            return reference[block, a, b]
        return path(block, h, a, b, mode)

    def check(walk):
        assert len(walk) == len(set(walk))
        assert all(edge(u, v) in edges for u, v in zip(walk, walk[1:] + walk[:1]))

    parity, candidates = 0, []
    for cycle in choices:
        pairs = {v: (top[v, cycle[i - 1]], top[v, cycle[(i + 1) % len(cycle)]])
                 for i, v in enumerate(cycle)}
        walk = [u for v in cycle for u in transit(v, "short")]
        check(walk)
        parity ^= len(walk) % 2
        if len(walk) % 2 == 0:
            candidates.append((cycle, pairs))
    assert not parity
    cycle, pairs = max(candidates, key=lambda item: len(item[0]))
    modes = {v: "short" for v in cycle}
    costs = {v: {m: len(transit(v, m)) for m in ("short", "long", "adjust")}
             for v in cycle}

    def total():
        return sum(costs[v][modes[v]] for v in cycle)

    def flip(v, mode):
        return (costs[v][mode] - costs[v]["short"]) % 2

    # These are small stress tests, not instances at the depth threshold.
    for v in cycle[:len(cycle) // 3]:
        modes[v] = "adjust"
    if total() % 2:
        for v in cycle[:len(cycle) // 3]:
            if flip(v, "adjust"):
                modes[v] = "short"
                stats["parity repairs"] += 1
                break
    assert total() % 2 == 0
    paired, groups = [], []
    for v in cycle:
        if modes[v] != "short":
            continue
        if flip(v, "long"):
            paired.append(v)
            if len(paired) == 2:
                groups.append(paired)
                paired = []
        else:
            groups.append([v])
    target = 1 << total().bit_length()
    jumps = [sum(costs[v]["long"] - costs[v]["short"] for v in g) for g in groups]
    assert all(jump % 2 == 0 for jump in jumps)
    for group, jump in zip(groups, jumps):
        if total() + jump >= target:
            break
        for v in group:
            modes[v] = "long"
    else:
        stats["no crossing"] += 1
        return
    delta = target - total()
    assert delta % 2 == 0
    ones, twos = [], []
    for root, vs in sides.items():
        if modes.get(root[:p]) == "adjust":
            (twos if len(vs) == 6 else ones).append(root)
    capacity = 2 * (len(twos) + len(ones) // 2)
    assert delta <= jump
    if capacity >= max(jumps):
        stats["reserve covers every jump"] += 1
    if capacity < delta:
        # The chosen small example misses the sufficient reserve test.
        stats["insufficient reserve"] += 1
        return
    raised.update(twos[:delta // 2])
    raised.update(ones[:delta - 2 * len(raised)])
    walk = [u for v in cycle for u in transit(v, modes[v])]
    assert len(walk) == target
    check(walk)
    stats["cycles"] += 1
    stats[f"length {target}"] += 1


if __name__ == "__main__":
    print("Three-edge cuts:", [check_cuts(d) for d in range(1, 7)])
    stats = Counter()
    for seed in range(120):
        check_lift(seed, stats)
    assert stats["reserve covers every jump"] > 0 and stats["parity repairs"] > 0
    assert stats["cycles"] + stats["insufficient reserve"] + stats["no crossing"] == 120
    print(dict(sorted(stats.items())))
