"""Exercise matching faces, the cut annihilator, and unit objective excess."""

from functools import lru_cache
from itertools import combinations


def normalized(edges):
    return sorted(tuple(sorted(e)) for e in edges)


def masks_for_matchings(n, edges):
    incident = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        incident[u].append((v, i))
        incident[v].append((u, i))

    @lru_cache(None)
    def on(vertices):
        if not vertices:
            return (0,)
        v = (vertices & -vertices).bit_length() - 1
        return tuple((1 << i) | tail for u, i in incident[v] if (vertices >> u) & 1
                     for tail in on(vertices ^ (1 << u) ^ (1 << v)))

    return on


def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def fundamental_cycles(n, edges):
    reach = {0: 0}
    tree = set()
    while len(reach) < n:
        count = len(reach)
        for i, (u, v) in enumerate(edges):
            if (u in reach) != (v in reach):
                if v in reach:
                    u, v = v, u
                tree.add(i)
                reach[v] = reach[u] ^ (1 << i)
        assert len(reach) > count
    return [reach[u] ^ reach[v] ^ (1 << i) for i, (u, v) in enumerate(edges) if i not in tree]


def verify_face(size):
    edges = normalized([(i, (i + 1) % size) for i in range(size)] +
                       [(size + i, size + (i + 2) % size) for i in range(size)] +
                       [(i, size + i) for i in range(size)])
    n = 2 * size
    e = edges.index((0, size))
    avoid = [m for m in masks_for_matchings(n, edges)((1 << n) - 1) if not m >> e & 1]
    triples = [{0, 1, size - 1}, {size, size + 2, 2 * size - 2}]
    groups = triples + [{v} for v in range(n) if all(v not in t for t in triples)]
    owner = {v: i for i, group in enumerate(groups) for v in group}
    # Keep original edge labels for the actual restriction/lift map.
    mapped = [(tuple(sorted((owner[u], owner[v]))), i) for i, (u, v) in enumerate(edges)
              if i != e and owner[u] != owner[v]]
    pairs = [uv for uv, _ in mapped]
    assert len(set(pairs)) == len(pairs)
    k = len(groups)
    full = (1 << k) - 1
    reduced = masks_for_matchings(k, pairs)
    projections = [sum(1 << j for j, (_, i) in enumerate(mapped) if m >> i & 1) for m in avoid]
    assert len(projections) == len(set(projections))
    assert set(reduced(full)) == set(projections)
    for p, q in combinations(range(k), 2):
        remaining = full ^ (1 << p) ^ (1 << q)
        assert reduced(remaining)
        seen = remaining & -remaining
        while True:
            old = seen
            for u, v in pairs:
                if remaining >> u & 1 and remaining >> v & 1 and seen & ((1 << u) | (1 << v)):
                    seen |= (1 << u) | (1 << v)
            if old == seen:
                break
        assert seen == remaining
    cycles = fundamental_cycles(n, edges)
    assert binary_rank(m ^ avoid[0] for m in avoid) == len(cycles) - 2
    # If every avoiding row meets P in a cut, P annihilates each listed intersection.
    # Codimension one checks every marked set at once; the deleted edge is in the kernel.
    assert binary_rank(c & m for c in cycles for m in avoid) == len(edges) - 1
    return len(avoid)


def unit_excess():
    n = 8
    edges = normalized([(v, v ^ bit) for v in range(n) for bit in (1, 2, 4) if v < (v ^ bit)])
    matchings = masks_for_matchings(n, edges)((1 << n) - 1)
    patterns = {tuple((m >> i) & 1 for m in matchings) for i in range(len(edges))}
    count = 0
    for marked in range(1 << len(edges)):
        values = [(m & marked).bit_count() for m in matchings]
        mu = min(values)
        if marked.bit_count() - 3 * mu == 1:
            assert tuple(x - mu for x in values) in patterns
            count += 1
    return count


if __name__ == "__main__":
    for size in (7, 9, 11):
        print(f"G({size},2): {verify_face(size)} avoiding matchings; exact cut kernel, "
              "physical projections and brick retract")
    print(f"{unit_excess()} unit-excess cube edge objectives, all given by a single edge")
