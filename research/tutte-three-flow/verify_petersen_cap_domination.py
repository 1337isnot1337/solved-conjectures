"""Compare cap and path sections on one fixed eleven-socket boundary."""

from collections import Counter
from itertools import combinations


def masks_of_size(size, population):
    return [sum(1 << i for i in labels)
            for labels in combinations(range(population), size)]


def main():
    pairs = masks_of_size(2, 11)
    distinguished_pairs = [3 << (2 * i) for i in range(5)]
    pair_unions = {p | q for p, q in combinations(distinguished_pairs, 2)}

    # The negative sockets avoid socket 10. Either four different pairs
    # are represented or exactly two complete pairs are represented.
    rows = [row for row in masks_of_size(4, 10)
            if not any(row & p == p for p in distinguished_pairs)
            or row in pair_unions]
    caps = [wires for wires in combinations(pairs, 3)
            if (wires[0] | wires[1] | wires[2]).bit_count() == 6]
    assert len(rows) == 90 and len(caps) == 6930

    # Bit j records that the j-th cap accepts this row.
    accepted_caps = {
        row: sum(1 << j for j, wires in enumerate(caps)
                 if all((row & p).bit_count() == 1 for p in wires))
        for row in rows
    }
    all_caps = (1 << len(caps)) - 1
    # A certifying cap contains no row that fails at either endpoint.
    blocked_caps = {}
    for end in masks_of_size(4, 11):
        blocked = 0
        for row in rows:
            if (row & end).bit_count() == 2:
                blocked |= accepted_caps[row]
        blocked_caps[end] = blocked

    histogram = Counter()
    for a, b in combinations(blocked_caps, 2):
        if a & b:
            continue
        certificates = all_caps & ~(blocked_caps[a] | blocked_caps[b])
        assert bool(certificates) == (a not in pair_unions or b not in pair_unions)
        histogram[certificates.bit_count()] += 1

    assert histogram == {0: 15, 2: 960, 5: 960, 8: 120, 10: 960,
                         13: 480, 14: 960, 20: 600, 27: 240, 64: 480}
    print("All 5,760 non-Petersen paths dominate at least two smaller caps.")
    print("Only the 15 Petersen paths have zero three-wire certificates.")


if __name__ == "__main__":
    main()
