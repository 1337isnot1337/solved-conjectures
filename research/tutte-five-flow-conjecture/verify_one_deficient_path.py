"""Check currents, deficient shores, and all left/right permission pairs."""

from collections import defaultdict
from itertools import combinations
from random import Random


def build(n, seed):
    rng = Random(seed)
    count = 5 * n
    edges = []
    bags = {}
    halves = []
    left = []
    right = []

    for half in range(2):
        hub = "P" if half == 0 else "Q"
        currents = 1 - 2 * half

        def core(sheet, label):
            vertex = (half, sheet, label)
            bags[vertex] = hub
            return vertex

        def edge(u, v, value):
            edges.append((u, v, currents * value))
            return len(edges) - 1

        rail = [(half, "rail", i) for i in range(2 * count + 1)]
        x, y = (half, "x"), (half, "y")
        for vertex in [x, y] + rail[::2]:
            bags[vertex] = hub
        groups = []
        for i in range(count):
            groups.append((edge(rail[2*i], rail[2*i+1], 3),
                           edge(rail[2*i+2], rail[2*i+1], 3)))
        (left if not half else right).extend(groups)
        outlets = []
        for sheet in range(n):
            for sources, sink in [((0, 1), 5), ((2, 3), 6), ((4, 8), 7)]:
                for s in sources:
                    edge(core(sheet, s), core(sheet, sink), 1)
            for s, target in [(0, 6), (1, 8), (2, 7), (3, 8), (4, 5)]:
                if sheet == 0 and s == 1:
                    continue
                # This independent shift connects the lift even with all
                # edges of type 1 -> 8 deleted.
                dest = (sheet + (s == 3)) % n
                edge(core(sheet, s), core(dest, target), 3)
            outlets.extend(core(sheet, j) for j in range(5))
        special = outlets.pop()
        rng.shuffle(outlets)
        for source, site in zip(outlets, rail[2:-1:2]):
            edge(source, site, 1)
        edge(special, x, 1)
        edge(rail[-1], x, 1)
        edge(rail[-1], y, 1)
        edge(core(0, 1), x, 3)
        edge(y, core(0, 8), 3)
        edge(y, rail[0], 3)
        halves.append(rail)
    a, b = halves
    perm = list(range(count))
    rng.shuffle(perm)
    for i, j in enumerate(perm):
        u, v = a[2*i+1], b[2*j+1]
        edges.append((u, v, 1))
        bags[u] = bags[v] = i
    p, q = a[0], b[0]
    mark = len(edges)
    edges.append((p, q, 3))
    return edges, bags, p, q, mark, [x[0] for x in left], [right[j][0] for j in perm], a, b, perm


def reach(adj, start):
    queue = [start]
    seen = {start}
    for v in queue:
        for u in adj[v]:
            if u not in seen:
                seen.add(u)
                queue.append(u)
    return seen


def check(n, seed, exhaustive):
    edges, bags, p, q, mark, left, right, a, b, perm = build(n, seed)
    N = 5*n
    ordinary = defaultdict(set)
    free = defaultdict(set)
    heavy = defaultdict(set)
    divergence = {v: 0 for v in bags}
    paid = {}
    for i, (u, v, value) in enumerate(edges):
        assert u != v and v not in ordinary[u]
        ordinary[u].add(v)
        ordinary[v].add(u)
        divergence[u] += value
        divergence[v] -= value
        if value < 0:
            u, v = v, u
        free[v].add(u)
        if abs(value) == 1:
            free[u].add(v)
        else:
            paid[i] = (u, v)
            heavy[u].add(v)
            heavy[v].add(u)
    assert len(ordinary) == 38*n + 6 and all(len(vs) == 3 for vs in ordinary.values())
    divergence[p] += 2
    divergence[q] -= 2
    assert set(divergence.values()) == {-5, 5}
    remaining = set(ordinary)
    while remaining:
        part = reach(heavy, next(iter(remaining)))
        assert sum(len(heavy[v]) for v in part) == 2*(len(part)-1)
        remaining -= part

    groups = {label: {v for v in bags if bags[v] == label} for label in set(bags.values())}
    assert reach(free, p) == groups["P"]
    reverse = defaultdict(set)
    for u, vs in free.items():
        for v in vs:
            reverse[v].add(u)
    assert reach(reverse, q) == groups["Q"]
    for i in range(N):
        for site in groups[i]:
            reached = reach(free, site)
            assert reached - {p} == groups[i] | (groups["P"] - {p})
    interiors = set(a[2:-1]) | set(b[2:-1])
    external = sum((u in interiors) != (v in interiors)
                   for u, v, value in edges if abs(value) == 1)
    assert external == 2*N - 2*(perm[0] == 0)
    assert {i for i,(u,v,_) in enumerate(edges) if bags[u] != bags[v]} == {
        i for i,(u,v,_) in enumerate(edges) if u in a+b and v in a+b and abs(edges[i][2]) == 3
    }
    for i, j in ((i, j) for i in range(N) for j in range(N)):
        u, v = paid[left[i]]
        w, z = paid[right[j]]
        free[u].add(v)
        free[w].add(z)
        assert (q in reach(free, p)) == (i == j)
        free[u].remove(v)
        free[w].remove(z)

    if exhaustive:
        # Test one forbidden merge for every pair of distinct regions.
        for a_label, b_label in combinations(groups, 2):
            common = object()
            merged = {v: common if label in (a_label, b_label) else v for v, label in bags.items()}
            contracted = defaultdict(set)
            for v, vs in free.items():
                contracted[merged[v]].update(merged[w] for w in vs)
            labels = {a_label, b_label}
            needed = []
            if "P" in labels and "Q" not in labels:
                needed = [right[next(i for i in labels if i != "P")]]
            elif "Q" in labels and "P" not in labels:
                needed = [left[next(i for i in labels if i != "Q")]]
            elif "P" not in labels and "Q" not in labels:
                needed = [left[a_label], right[b_label]]
            for index in needed:
                v, w = paid[index]
                contracted[merged[v]].add(merged[w])
            assert merged[q] in reach(contracted, merged[p])
        for mask in range(1 << N):
            shore = set(groups["P"])
            for i in range(N):
                if mask & (1 << i):
                    shore.update(groups[i])
            width = sum((u in shore) != (v in shore) for u, v, _ in edges)
            assert width == 2*N+1
            assert sum(divergence[v] for v in shore) - 3*width == 2
            for side in [shore, set(ordinary) - shore]:
                adj = {v: ordinary[v] & side for v in side}
                assert reach(adj, next(iter(side))) == side
    # One genuine cycle repair for each physical rung, evaluated with the
    # reference edge signs on the original graph and the mark set to zero.
    lookup = {frozenset((u, v)): i for i, (u, v, _) in enumerate(edges)}
    for i, j in enumerate(perm):
        walk = a[:2*i+2] + b[2*j+1::-1] + [p]
        values = [value for _, _, value in edges]
        values[mark] = 0
        for u, v in zip(walk, walk[1:]):
            k = lookup[frozenset((u, v))]
            values[k] += 1 if edges[k][0] == u else -1
        divergences = defaultdict(int)
        for (u, v, _), value in zip(edges, values):
            assert value % 5
            divergences[u] += value
            divergences[v] -= value
        assert all(t % 5 == 0 for t in divergences.values())
    return 1 << N if exhaustive else 0, N*N, N


if __name__ == "__main__":
    for n, seed, exhaustive in [(1, 2, True), (2, 7, True), (7, 10, False)]:
        t = check(n, seed, exhaustive)
        print(f"{38*n+6} vertices: {t[0]} enumerated bonds, {t[1]} left/right tests, {t[2]} physical cycle repairs")
