"""Exact tests for SHORT-FACTORS.md. Run with Python 3.10+."""
from collections import Counter
from itertools import product

from check_squares import optimum, direct, adjacency


def cycles(sizes):
    edges = []
    block = []
    for i, k in enumerate(sizes):
        base = len(block)
        edges.extend((base + j, base + (j+1) % k) for j in range(k))
        block.extend([i] * k)
    return edges, block


def generate(sizes):
    # Try every order of block sizes. Number blocks as discovered and rotate
    # each new one to put the first incoming edge at its port zero.
    base, block = cycles(sizes)
    boundaries = [sum(sizes[:i+1]) for i in range(len(sizes))]

    def visit(used, seen, pairs):
        if 2*len(pairs) == len(block):
            yield base, pairs
            return
        free = ((1 << boundaries[seen-1]) - 1) ^ used
        if not free:
            return
        i = (free & -free).bit_length() - 1
        for j in range(i+1, boundaries[seen-1]):
            if (used >> j & 1) or (block[i] == block[j] and
                                   (sizes[block[i]] != 4 or j-i != 2)):
                continue
            yield from visit(used | (1 << i) | (1 << j), seen, pairs + [(i, j)])
        if seen < len(sizes):
            j = boundaries[seen-1]
            yield from visit(used | (1 << i) | (1 << j), seen+1,
                             pairs + [(i, j)])
    yield from visit(0, 1, [])


def side(adj, i, j):
    # Flood from i after deleting the edge to j.
    queue = 1 << i
    reached = 0
    while queue:
        u = queue & -queue
        queue ^= u
        reached |= u
        v = u.bit_length() - 1
        queue |= adj[v] & ~reached & ~(1 << j if i == v else 0)
    return reached


def rooted(adj, mask, v):
    a = m = 0
    z = mask
    while z:
        if direct(adj, z):
            m = max(m, z.bit_count())
            if not (z >> v & 1):
                a = max(a, z.bit_count())
        z = (z-1) & mask
    n = mask.bit_count()
    assert 2*a >= n-1 and 2*m >= n+1
    return a, m


def check(n, base, pairs):
    adj = adjacency(n, base+pairs)
    best = optimum(n, base+pairs)
    assert 2*best > n
    cuts = 0
    for i, j in pairs:
        s = side(adj, i, j)
        if s >> j & 1:
            continue
        cuts += 1
        a, m = rooted(adj, s, i)
        b, u = rooted(adj, ((1 << n)-1) ^ s, j)
        assert best == max(a+u, b+m)
    return cuts


def main():
    counts = Counter()
    for k in range(2, 5):
        for sizes in product((3, 4), repeat=k):
            if 3 not in sizes or sum(sizes) % 2:
                continue
            for base, pairs in generate(sizes):
                c = check(sum(sizes), base, pairs)
                counts[k, c] += 1
    print("patterns by (blocks, bridges)", sorted(counts.items()), flush=True)
    # Exercise interior and pendant nodes of the bridge tree explicitly.
    # Each leaf joins a triangle to a square by
    # two links with the remaining square ports joined by a diagonal.
    def leaf(b):
        return [(b, b+3), (b+1, b+5), (b+4, b+6)], b+2

    for k in (3, 4):
        base, _ = cycles((k,) + (3, 4)*k)
        pairs = []
        for i in range(k):
            links, terminal = leaf(k+7*i)
            pairs.extend(links + [(i, terminal)])
        assert optimum(8*k, base+pairs) > 4*k
        for i in range(k):
            adj = adjacency(8*k, base+pairs)
            t = k+7*i+2
            s = side(adj, t, i)
            assert s.bit_count() == 7
            rooted(adj, s, t)
    # Chain through a central square with two live ports opposite or adjacent.
    for j in (1, 2):
        base, _ = cycles((4, 4, 3, 4, 3, 4))
        l1, t1 = leaf(8)
        l2, t2 = leaf(15)
        pairs = l1 + l2 + [(0, t1), (j, t2), (5, 7)]
        a, b = sorted({1, 2, 3} - {j})
        pairs += [(a, 4), (b, 6)]
        n = 22
        assert optimum(n, base+pairs) > n//2
        adj = adjacency(n, base+pairs)
        for v, w in [(0, t1), (j, t2)]:
            s = side(adj, v, w)
            assert s.bit_count() == 15
            rooted(adj, s, v)
    print("branching and two-bridge attachments passed")


if __name__ == "__main__":
    main()
