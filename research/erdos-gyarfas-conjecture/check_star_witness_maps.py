"""Check the triangular patches and local counts in STAR-WITNESS-MAPS.md."""

from collections import Counter
from itertools import pairwise

# Pentagons numbered 0..3, sides 5*i+j oriented from j to j+1 mod 5.
PAIRING = ((0, 5), (1, 10), (2, 14), (3, 17), (4, 16),
           (6, 15), (7, 19), (8, 12), (9, 11), (13, 18))


def patch(s):
    """List the actual oriented triangles. First n sites are on the boundary."""
    n = s * (s - 1) + 1
    b = n + s
    triangles = [(b, n - 1, 0)]
    for i in range(s):
        a = n + i
        x = i * (s - 1)
        y = x + s - 1
        triangles.extend([(b, x, a), (b, a, y)])
        triangles.extend((a, t, t + 1) for t in range(x, y))
    directed = Counter((i, j) for t in triangles for i, j in pairwise(t + t[:1]))
    assert all(v == 1 for v in directed.values())
    assert {(i, j) for i, j in directed if (j, i) not in directed} == {
        (i, (i + 1) % n) for i in range(n)}
    count = Counter(i for t in triangles for i in t)
    assert count[b] == 2 * s + 1
    assert {count[i] for i in range(n, b)} == {s + 1}
    assert all(b in t or any(n <= v < b for v in t) for t in triangles)
    return [count[i] for i in range(n)]


def surface(s):
    weights = patch(s)
    n = len(weights)
    q = (n - 3) // 2
    assert q % 2 == 1 and weights[q:q + 3] == [2, 4, 2]
    assert sum(weights[:q]) == sum(weights[-q:]) == s*s - 3
    parent = list(range(4*n))

    def root(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    used = set()

    def pair(i, j, reverse):
        assert i != j and i not in used and j not in used
        used.update([i, j])
        for t in (0, 1):
            a = i // n * n + (i + t) % n
            b = j // n * n + (j + (t ^ reverse)) % n
            parent[root(a)] = root(b)

    remaining = []
    for start in range(0, 4*n, n):
        for v in (start, start + n - q):
            for i in range(v, v + q - 1, 2):
                pair(i, i + 1, False)
        remaining.extend(start + i for i in [q - 1, q, q + 1, q + 2, n - 1])
    for i, j in PAIRING:
        pair(remaining[i], remaining[j], True)
    assert len(used) == 4*n
    degree = Counter()
    for i, w in enumerate(4*weights):
        degree[root(i)] += w
    assert len(degree) == 8 and set(degree.values()) == {s*s + 1}
    seen = {0}
    for _ in range(4):
        for i, j in PAIRING:
            if seen.intersection({i // 5, j // 5}):
                seen.update({i // 5, j // 5})
    assert len(seen) == 4
    return n, len(degree)


def powers(s):
    powers_of_two = {1 << i for i in range(2, (s*s).bit_length())}
    sizes = {s+1, s*s+1}
    sizes.update(2*s + 1 + (s-1)*t for t in range(s+1))
    shifts = [{n for n in sizes if n - d in powers_of_two} for d in range(5)]
    assert shifts == [set(), {s+1, 2*s+1, s*s+1}, {s*s+2}, set(), set()]


def choose_arcs():
    # Direct boundary enumeration in one cluster at s = 8. The central
    # cycle has 17 vertices and the eight added paths have seven new
    # sites each. The two ends of each shared edge must both stay on
    # every boundary of length 66.
    s = 8
    center = 2*s+1
    adj = [set() for _ in range(center + s*(s-1))]

    def add(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for i in range(center):
        add(i, (i+1) % center)
    for i in range(s):
        start = center + i*(s-1)
        for a, b in pairwise([2*i, *range(start, start+s-1), 2*i + 1]):
            add(a, b)
    cycles = []
    for v in range(len(adj)):
        stack = [(v,)]
        while stack:
            path = stack.pop()
            last = path[-1]
            if len(path) > 2 and last > path[1] and v in adj[last]:
                cycles.append(path)
            stack.extend(path + (u,) for u in adj[last] if u > v and u not in path)
    assert len(cycles) == 2**s + s
    good = [set(c) for c in cycles if len(c) == s*s+2]
    assert len(good) == s
    for v in range(len(adj)):
        assert any(v in c and len(adj[v] & c) == 2 for c in good)
    for c in good:
        assert set(range(center)) <= c
        for i in range(s):
            start = center + i*(s-1)
            assert len(c.intersection(range(start, start+s-1))) in {0, s-1}
    # Identify each set of vertices to one point. A projected boundary
    # must stay simple after equal consecutive entries are coalesced.
    def survives(path, groups):
        labels = {u: -k for k, g in enumerate(groups, 1) for u in g}
        seq = [labels.get(i, i) for i in path]
        image = [b for a, b in pairwise(seq + seq[:1]) if a != b]
        size = len(image)
        return size >= 4 and size & (size-1) == 0 and len(set(image)) == size

    for v in range(len(adj)):
        assert any(survives(p, [{v} | adj[v]]) for p in cycles)
    # Both ends of a shared edge, and a pair of inner leaf sites.
    both = {0, 1} | adj[0] | adj[1]
    assert not any(survives(p, [both]) for p in cycles)
    sep = [{v} | adj[v] for v in (center, center + 4)]
    assert not any(survives(p, sep) for p in cycles)
    # Between two consecutive contacts of different leaves.
    sides = [({a} | adj[a]) - {b} for a, b in [(1, 2), (2, 1)]]
    assert not any(survives(p, sides) for p in cycles)
    return len(cycles), len(good)


if __name__ == '__main__':
    for s in [8, 16, 32, 64, 128]:
        n, count = surface(s)
        powers(s)
        print(f"S={s}, boundary={n}, {count} centers of degree {s*s+1}")
    print("cluster cycles and two-above cycles", *choose_arcs())
