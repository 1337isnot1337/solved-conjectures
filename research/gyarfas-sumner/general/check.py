"""Check the two-step reduction on all small, topologically labelled posets."""

from collections import Counter
from itertools import combinations


def hasse(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        arcs = [0] * n
        for k, (x, y) in enumerate(pairs):
            if mask >> k & 1:
                arcs[x] |= 1 << y
        # Generate strict orders first, then take their transitive reductions.
        if any(arcs[y] & ~arcs[x] for x, y in pairs if arcs[x] >> y & 1):
            continue
        covers = arcs.copy()
        for x, y in pairs:
            if arcs[x] >> y & 1:
                covers[x] &= ~arcs[y]
        yield covers


def inspect(arcs, stats):
    n = len(arcs)
    out = [[y for y in range(x + 1, n) if row >> y & 1]
           for x, row in enumerate(arcs)]
    ways = Counter()
    for s in range(n):
        def extend(x, length):
            ways[s, x, length] += 1
            for y in out[x]:
                extend(y, length + 1)

        extend(s, 0)
    peak = max(ways.values())
    stats["orders"] += 1
    for x, z in combinations(range(n), 2):
        if z in out[x]:
            assert not any(ways[x, z, k] for k in range(2, n))
        assert ways[x, z, 2] == sum(z in out[y] for y in out[x])
    for r in range(1, 4):
        height = [0] * n
        for x, z in combinations(range(n), 2):
            if ways[x, z, 2] > r:
                height[z] = max(height[z], height[x] + 1)
        depth = max(height)
        assert (r + 1)**depth <= peak
        if depth:
            stats["nonempty threshold graphs"] += 1
            stats["tight path counts"] += (r + 1)**depth == peak
        for x, z in combinations(range(n), 2):
            if height[x] == height[z]:
                assert ways[x, z, 2] <= r


def examples():
    # Consecutive complete bipartite layers give 2^k equal-length routes.
    # Each transition is to the very next layer, hence a cover.
    for k in range(1, 21):
        counts = [1]
        for _ in range(k):
            counts = [sum(counts)] * 2
        assert sum(counts) == 2**k

    # Two intermediate vertices for every ordered pair of original
    # vertices i < j. All intermediate vertices have degree two and
    # the original vertices are independent, yet B_1 contains a clique.
    for n in range(2, 14):
        lower, upper = [set() for _ in range(n)], [set() for _ in range(n)]
        for i, j in combinations(range(n), 2):
            for bit in (0, 1):
                vertex = (i, j, bit)
                upper[i].add(vertex)
                lower[j].add(vertex)
        assert all(len(upper[i] & lower[j]) == 2
                   for i, j in combinations(range(n), 2))


if __name__ == "__main__":
    stats = Counter()
    for size in range(1, 7):
        for dag in hasse(size):
            inspect(dag, stats)
    examples()
    print(dict(stats))
