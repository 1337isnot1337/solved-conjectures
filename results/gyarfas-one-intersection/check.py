"""Check the four-uniform example directly, using only the Python standard library."""

from collections import Counter
from itertools import combinations, product


# Vertices 0, 1, 2, 3 in one block. The first coordinate selects the block.
FACTORS = (
    ((0, 1), (2, 3)),
    ((0, 2), (1, 3)),
    ((0, 3), (1, 2)),
)


def edges():
    for a, b in combinations(range(10), 2):
        for label, pairs in enumerate(FACTORS):
            for left, right in product(pairs, repeat=2):
                yield (4 * a + left[0], 4 * a + left[1],
                       4 * b + right[0], 4 * b + right[1]), label


def check_intersections():
    items = list(edges())
    assert len(items) == len(dict(items)) == 540
    assert {v for e, _ in items for v in e} == set(range(40))
    assert all(len(set(e)) == 4 and len({v % 4 for v in e}) > 1 for e, _ in items)
    by_size = Counter()
    for (e, t), (f, u) in combinations(items, 2):
        size = len(set(e).intersection(f))
        by_size[size] += 1
        if t == u:
            assert size % 2 == 0
    triangle = [(0, 1, 4, 5), (0, 2, 8, 10), (0, 3, 12, 15)]
    assert all(e in dict(items) for e in triangle)
    assert all(set(e).intersection(f) == {0} for e, f in combinations(triangle, 2))
    print("40 vertices, 540 edges. Intersection counts:", dict(sorted(by_size.items())))


def check_block_colorings():
    # A bit records a label and the common color on one of its pairs.
    masks = {}
    for colors in product(range(3), repeat=4):
        mask = 0
        for label, pairs in enumerate(FACTORS):
            for x, y in pairs:
                if colors[x] == colors[y]:
                    mask |= 1 << (3 * label + colors[x])
        masks[colors] = mask
    signatures = Counter(masks.values())
    assert sum(signatures.values()) == 81 and 0 not in signatures

    # Check the compression against the actual edges on two blocks.
    first_two = [e for e, _ in edges() if max(e) < 8]
    assert len(first_two) == 12
    for a, b in product(masks, repeat=2):
        coloring = a + b
        bad = any(len({coloring[v] for v in e}) == 1 for e in first_two)
        assert bad == bool(masks[a] & masks[b])

    # Keyed by the union of all signatures seen so far. A repeat between
    # two blocks is exactly a monochromatic edge joining those two blocks.
    counts = {0: 1}
    totals = []
    for _ in range(10):
        updated = Counter()
        for seen, count in counts.items():
            for mask, multiplicity in signatures.items():
                if not seen & mask:
                    updated[seen | mask] += count * multiplicity
        counts = updated
        totals.append(sum(counts.values()))
    assert totals[-2] > 0 and totals[-1] == 0
    print("Proper labeled 3-colorings on 1 through 10 blocks:", totals)


if __name__ == "__main__":
    check_intersections()
    check_block_colorings()
