"""Check all labelled four-plane candidates and the 35 matchings in the equality case."""

from collections import Counter
from itertools import combinations, product


def labelled_layouts():
    """Check the union cut on all 3- or 4-mark planes on seven labelled columns."""
    planes = [
        sum(1 << mark for mark in marks)
        for size in (3, 4)
        for marks in combinations(range(7), size)
    ]
    survivors = 0
    for family in combinations(planes, 4):
        overlaps = [a & b for a, b in combinations(family, 2)]
        if any(x.bit_count() > 1 for x in overlaps):
            continue
        occupied = [x for x in overlaps if x]
        if len(set(occupied)) != len(occupied):
            continue  # No column can occur in three planes.
        marked = (family[0] | family[1] | family[2] | family[3]).bit_count()
        # Extra unmarked shared columns would only decrease this cut.
        if 40 - 5 * len(occupied) + 9 - 2 * marked < 8:
            continue
        assert marked == 7 and len(occupied) == 5
        assert all(p.bit_count() == 3 for p in family)
        survivors += 1
    return survivors


PLANES = {
    "P": ("PQ", "PU", "PV"),
    "Q": ("PQ", "QU", "QV"),
    "U": ("PU", "QU", "u"),
    "V": ("PV", "QV", "v"),
}
MARKS = sorted({mark for labels in PLANES.values() for mark in labels})


def sews(target, reversed_plane=None):
    """Every plane matching omits two distinct columns; test the shared columns."""
    options = []
    for plane, labels in PLANES.items():
        shared = [mark for mark in labels if len(mark) == 2]
        # Omit the private root if selected (in U,V), or the unique exterior
        # wire owner in a reversed high plane. The remaining omissions are shared.
        private_omissions = int(plane.lower() in target) + int(plane == reversed_plane)
        options.append(combinations(shared, 2 - private_omissions))
    for omissions in product(*options):
        degrees = {mark: 2 + int(mark in target) for mark in MARKS if len(mark) == 2}
        for plane, omitted in zip(PLANES, omissions):
            for mark in omitted:
                degrees[mark] += 1 if plane == reversed_plane else -1
        if all(d in (1, 4) for d in degrees.values()):
            return True
    return False


def main():
    # Seven root labels on the five edges and two private vertices of K4-e,
    # up to the independent permutations of its high and low plane names.
    survivors = labelled_layouts()
    assert survivors == 1260
    totals = Counter()
    plane_triples = set(map(frozenset, PLANES.values()))
    for target in map(frozenset, combinations(MARKS, 3)):
        direct = sews(target)
        assert direct == (target not in plane_triples)
        if not direct:
            assert sews(target, "P") or sews(target, "Q")
        totals[direct] += 1
    assert totals == {True: 31, False: 4}
    print(f"{survivors} labelled equality layouts; 31 default and 4 one-reversal triples")


if __name__ == "__main__":
    main()
