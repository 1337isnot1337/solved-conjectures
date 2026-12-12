"""Finite cross-checks of the line-diameter product. Python >= 3.10."""
from itertools import combinations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert u != v and not adj[u] >> v & 1
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def pairs(adj):
    return [(u, v) for u, row in enumerate(adj) for v in bits(row) if u < v]


def line_check(adj, t, selected=None):
    """Require that every selected edge meets each selected edge's endpoint ball."""
    edges = pairs(adj) if selected is None else selected
    n = len(adj)
    inside = [0] * n
    for u, v in edges:
        assert adj[u] >> v & 1
        inside[u] |= 1 << v
        inside[v] |= 1 << u
    balls = [1 << u for u in range(n)]
    for _ in range(t - 1):
        balls = [ball | union(adj[w] for w in bits(ball)) for ball in balls]
    for u, v in edges:
        outside = ((1 << n) - 1) ^ (balls[u] | balls[v])
        assert all(inside[w] & outside == 0 for w in bits(outside))


def union(sets):
    answer = 0
    for s in sets:
        answer |= s
    return answer


def truncated_witt():
    # An explicit binary cyclic code supplies 506 eight-sets on 23 points.
    generator = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
    words = [0]
    for j in range(12):
        words += [x ^ (generator << j) for x in words]
    blocks = [x for x in words if x.bit_count() == 8]
    assert len(set(blocks)) == len(blocks) == 506
    adj = graph(506, ((u, v) for u, v in combinations(range(506), 2)
                      if not blocks[u] & blocks[v]))
    assert all(row.bit_count() == 15 for row in adj)
    assert len(pairs(adj)) == 3795
    line_check(adj, 3)
    print("Truncated Witt: 506 vertices, 3795 edges, degree 15, line diameter <= 3")
    return adj


def lift(seed, t, marked=None):
    # B is the cycle of length 2t-1, so its diameter is t-1.
    n = 2 * t - 1
    relation = [(x, (x + j) % n) for x in range(n) for j in (-1, 0, 1)]
    edges = pairs(seed)
    if marked is None:
        marked = edges
    line_check(seed, t, marked)
    product = graph(n * len(seed), ((u*n+x, v*n+y) for u, v in edges for x, y in relation))
    selected = [(u*n+x, v*n+y) for u, v in marked for x, y in relation]
    assert len(set(selected)) == 3 * n * len(marked)
    assert max(map(int.bit_count, product)) == 3 * max(map(int.bit_count, seed))
    line_check(product, t, selected)
    return len(selected)


if __name__ == "__main__":
    truncated_witt()
    # Test small extremal seeds, an irregular seed, and auxiliary edges.
    for t in range(2, 8):
        n = 2*t+1
        cycle = graph(n, [(i, (i+1) % n) for i in range(n)])
        assert lift(cycle, t) == 3*(2*t-1)*n
        assert lift(graph(2, [(0, 1)]), t) == 3*(2*t-1)
        assert lift(graph(4, [(0, 1), (1, 2), (2, 3)]), t) == 9*(2*t-1)
        cycle_marked = graph(2*t+2, [(i, (i+1) % (2*t+2)) for i in range(2*t+2)])
        assert lift(cycle_marked, t, [(0, 1), (t, t+1)]) == 6*(2*t-1)
    print("Lifted line-distance checks passed for t = 2,...,7")
