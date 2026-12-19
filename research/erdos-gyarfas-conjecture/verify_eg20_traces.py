"""Independent walks, simple-cycle and matrix checks for TRACE-INTERSECTIONS-EG20.md."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations


def graph(edges):
    adj = defaultdict(set)
    for a, b in edges:
        assert a != b
        adj[a].add(b)
        adj[b].add(a)
    return dict(adj)


def triangle_expansion():
    """Construct a Petersen graph using a rim, spokes and the inner star."""
    edges = []
    for i in range(5):
        edges.extend([(i, (i+1) % 5), (i, 5+i), (5+i, 5+(i+2) % 5)])
    base = graph(edges)
    wires = [((x, y), (y, x)) for x, y in edges]
    local = [((x, a), (x, b)) for x in base for a, b in combinations(base[x], 2)]
    adj = graph(wires + local)
    order = [0, 1, 2, 3, 4, 9, 6, 8, 5, 7]
    path = []
    for i, x in enumerate(order):
        first = [order[i-1]] if i else []
        last = [order[i+1]] if i+1 < len(order) else [9]
        via = first + sorted(base[x] - set(first+last)) + last
        path.extend((x, v) for v in via)
    assert len(path) == len(set(path)) == len(adj)
    assert all(y in adj[x] for x, y in zip(path, path[1:]))
    assert sorted(path.index(x) for x in adj[path[-1]]) == [16, 27, 28]
    return base, adj


def simple(adj, limit):
    """Enumerate rooted oriented simple cycles via vertex DFS."""
    counts = Counter()

    def extend(root, v, seen):
        if root in adj[v] and len(seen) >= 3:
            counts[len(seen)] += 1
        if len(seen) < limit:
            for w in adj[v] - seen:
                extend(root, w, seen | {w})

    for root in adj:
        extend(root, root, {root})
    return counts


def walk_histogram(adj, length):
    """Count rooted cyclically nonbacktracking walks by self-intersection defect."""
    hist = Counter()

    def extend(path):
        v = path[-1]
        if len(path) < length:
            for w in adj[v]:
                if len(path) == 1 or w != path[-2]:
                    extend(path + (w,))
        elif path[0] in adj[v] and path[0] != path[-2] and path[1] != v:
            vertices = Counter(path)
            edges = Counter(frozenset((path[i-1], x)) for i, x in enumerate(path))
            defect = sum(n*(n-1)//2 for n in vertices.values())
            defect -= sum(m*(m-1)//2 for m in edges.values())
            assert defect >= 0
            hist[defect] += 1

    for v in adj:
        extend((v,))
    return hist


def matrix_moments(adj, length):
    """Use the independent cut-at-two-positions formula for Z and M1."""
    turns = [(u, v, w) for v in adj for u, w in permutations(adj[v], 2)]
    successors = {(u, v, w): [(v, w, z) for z in adj[w] - {v}] for u, v, w in turns}
    powers = [{a: Counter({a: 1}) for a in turns}]
    for _ in range(length):
        nxt = {}
        for a, row in powers[-1].items():
            nxt[a] = counts = Counter()
            for b, mul in row.items():
                for c in successors[b]:
                    counts[c] += mul
        powers.append(nxt)
    z = sum(powers[-1][a][a] for a in turns)
    contribution = 0
    for a in turns:
        u, v, w = a
        for s, t in permutations(adj[v], 2):
            b = (s, v, t)
            twice_kernel = 2 - len({u, w} & {s, t})
            for d in range(1, length):
                contribution += twice_kernel * powers[d][a][b] * powers[length-d][b][a]
    return z, Fraction(length * contribution, 4)


def check(adj, length):
    cycles = simple(adj, length)
    hist = walk_histogram(adj, length)
    z, m1 = matrix_moments(adj, length)
    assert sum(hist.values()) == z
    assert sum(k*v for k, v in hist.items()) == m1
    assert hist[0] == sum(v for k, v in cycles.items() if length % k == 0)
    if cycles and length < 3 * min(cycles):
        assert max(hist, default=0) <= 2
        m2 = sum(k*k*v for k, v in hist.items())
        assert 2*hist[0] == 2*z - 3*m1 + m2
    print(f"n={len(adj)}, L={length}, Z={z}, M1={m1}, D={dict(sorted(hist.items()))}")
    return hist


def four_paths():
    edges = []
    for i, size in enumerate((3, 3, 3, 7)):
        verts = ["x"] + [(i, j) for j in range(size-1)] + ["y"]
        edges.extend(zip(verts, verts[1:]))
    return graph(edges)


if __name__ == "__main__":
    assert __debug__
    petersen, expanded = triangle_expansion()
    assert check(graph((i, (i+1) % 4) for i in range(4)), 8) == {0: 8}
    assert check(graph(combinations(range(4), 2)), 8)[2] > 0
    assert check(petersen, 8)[0] > 0
    assert set(simple(expanded, 8)) == {3}
    assert check(expanded, 8) == {1: 8 * 15 * 4}
    assert check(four_paths(), 16)[2] > 0
