"""Verify the 22-vertex triangle example, its connectivity, cuts, and orientation."""

from collections import Counter
from itertools import combinations


def example_edges():
    edges = {
        (a, b)
        for aa, bb in [(range(4), range(8, 13)), (range(4, 8), range(13, 18))]
        for a in aa
        for b in bb
    }
    edges.difference_update({(0, 8), (1, 8), (4, 16), (5, 14), (4, 13)})
    edges.add((4, 8))
    edges.update((v, 21) for v in (0, 1, 4, 5, 8, 9, 13, 14, 15))
    edges.update(combinations((18, 19, 20), 2))
    for t, endpoints in [(18, (11, 14, 16)), (19, (12, 13, 16)), (20, (8, 10, 17))]:
        edges.update((b, t) for b in endpoints)
    return edges


def verify():
    edges = example_edges()
    neighbors = [0] * 22
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    assert [mask.bit_count() for mask in neighbors] == [5] * 21 + [9]

    # Connectivity after every triple deletion implies four-vertex-connectivity here.
    full = (1 << 21) - 1
    for triple in combinations(range(21), 3):
        alive = full ^ sum(1 << v for v in triple)
        seen = 0
        pending = alive & -alive
        while pending:
            bit = pending & -pending
            seen |= bit
            pending = (pending | neighbors[bit.bit_length() - 1]) & alive & ~seen
        assert seen == alive

    # Count cuts once, always taking the side away from vertex 21. A Gray-code
    # step changes one vertex, so the cut size is updated by its degree imbalance.
    histogram = Counter()
    previous = width = 0
    for i in range(1, 1 << 21):
        shore = i ^ (i >> 1)
        bit = shore ^ previous
        mask = neighbors[bit.bit_length() - 1]
        change = mask.bit_count() - 2 * (mask & previous).bit_count()
        width += change if bit & shore else -change
        if 2 <= shore.bit_count() <= 20:
            histogram[width] += 1
        previous = shore
    assert sum(histogram.values()) == 2097129 and min(histogram) == 8
    assert [histogram[k] for k in range(8, 12)] == [49, 3, 166, 188]

    b_tails = {
        (8, 2), (9, 3), (13, 6), (15, 7), (10, 20), (11, 18),
        (12, 19), (14, 18), (16, 18), (17, 20),
    }
    triangle = {(19, 18), (19, 20), (18, 20)}
    prescribed = b_tails | triangle
    assert {tuple(sorted(edge)) for edge in prescribed} <= edges
    outdegrees = [0] * 22
    for a, b in edges:
        if b == 21:
            tail = 21
        elif (a, b) in prescribed:
            tail = a
        elif (b, a) in prescribed:
            tail = b
        else:
            tail = b if 8 <= a < 18 else a
        outdegrees[tail] += 1
    assert outdegrees[21] == 9 and set(outdegrees[:21]) == {1, 4}
    print("1330 vertex deletions, 2097129 cuts, and a nine-out orientation verified")


if __name__ == "__main__":
    verify()
