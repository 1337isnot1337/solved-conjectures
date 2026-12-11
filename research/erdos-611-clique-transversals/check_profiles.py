"""Exact finite tests of the packing and path arguments for Erdős #611."""

from collections import Counter
from itertools import combinations

HEIGHT = 3
N = 1 << HEIGHT
ALL = (1 << N) - 1
UNIT = N * N


def slots(node):
    depth = node.bit_length() - 1
    size = N >> depth
    start = size * (node - (1 << depth))
    return ((1 << size) - 1) << start


def frontier(mask):
    """Maximal nonempty dyadic subcells contained in a set of slots."""
    return [v for v in range(1, 2 * N)
            if not slots(v) & ~mask and (v == 1 or slots(v // 2) & ~mask)]


def score(full, node):
    """Sum the squared contributions in units of 1/N²."""
    total = 0
    while node > 1:
        other = slots(node ^ 1)
        parent_size = slots(node // 2).bit_count()
        total += sum((N * slots(v).bit_count() // parent_size) ** 2
                     for v in full if slots(v) & other == slots(v))
        node //= 2
    return total


def check_paths(leaves, scores):
    heights = {}
    for leaf in leaves:
        v, distance = leaf, 0
        while v:
            heights[v] = max(heights.get(v, 0), distance)
            v //= 2
            distance += 1
    generations = {1: 0}
    for v in sorted(heights):
        children = [w for w in (2 * v, 2 * v + 1) if w in heights]
        for w in children:
            heavy = max(children, key=heights.get)
            generations[w] = generations[v] + int(w != heavy)
    counts = Counter(generations[v] for v in leaves)
    edges = len(heights) - 1
    assert sum(i * n for i, n in counts.items()) <= edges
    limit = max(scores[v] for v in leaves)
    for level in range(max(counts) + 1):
        for d in range(1, HEIGHT + 1):
            assert counts[level + 1] * d * UNIT <= (
                limit * 4 ** d * counts[level] * d + edges * UNIT)


def check():
    table = {}
    paths = comparisons = 0
    for mask in range(ALL + 1):
        full = frontier(mask)
        assert sum(slots(v) for v in full) == mask
        scores = {v: score(full, v) for v in range(1, 2 * N)}
        table[mask] = scores
        assert all(0 <= scores[v] - scores[v // 2] <= UNIT
                   for v in range(2, 2 * N))
        assert sum(scores[x] for x in range(N, 2 * N)
                   if not slots(x) & mask) <= mask.bit_count() * UNIT
        for k in range(1, len(full) + 1):
            for leaves in combinations(full, k):
                if len({v.bit_length() for v in leaves}) == k:
                    check_paths(leaves, scores)
                    paths += 1

    for b in range(ALL + 1):
        for a in range(b + 1):
            if a & ~b:
                continue
            for x in range(N, 2 * N):
                if b & slots(x):
                    continue
                v = x
                while v:
                    assert table[a][v] <= table[b][x]
                    comparisons += 1
                    v //= 2
    print(f"{len(table)} sets, {comparisons} monotonicity checks, "
          f"{paths} distinct-depth selections")


if __name__ == "__main__":
    check()
