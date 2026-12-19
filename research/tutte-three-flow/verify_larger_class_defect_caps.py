"""Check every minimum-order cap with a single defect in the larger class."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

from verify_bipartite_nine_port_caps import matching


def smallest_marked_caps():
    # A0,A1 are the designated defect endpoints; all six A vertices own ports.
    # Each endpoint misses two of the five B vertices; each other A misses one.
    # B0,B1,B2 own the three smaller-class ports.
    pairs = list(combinations(range(5), 2))
    orders = [a + b for a in permutations(range(3)) for b in permutations((3, 4))]
    seen = set()
    for endpoints in combinations_with_replacement(pairs, 2):
        for remaining in combinations_with_replacement(range(5), 4):
            if (endpoints, remaining) in seen:
                continue
            missing = Counter([*endpoints[0], *endpoints[1], *remaining])
            if [missing[i] for i in range(5)] != [2, 2, 2, 1, 1]:
                continue
            for order in orders:
                ends = tuple(sorted(tuple(sorted(order[j] for j in edge)) for edge in endpoints))
                rest = tuple(sorted(order[j] for j in remaining))
                seen.add((ends, rest))
            rows = (*endpoints, *((j,) for j in remaining))
            yield [set(range(5)) - set(absent) for absent in rows]


def check_width(rows):
    neighbors = [0] * 11
    for i, row in enumerate(rows):
        for j in row:
            neighbors[i] |= 1 << (6 + j)
            neighbors[6 + j] |= 1 << i
    neighbors[0] |= 1 << 1
    neighbors[1] |= 1
    cuts = [0] * (1 << 11)
    for shore in range(1, 1 << 11):
        prior = shore & (shore - 1)
        new = (shore ^ prior).bit_length() - 1
        cuts[shore] = cuts[prior] + 5 - 2 * (neighbors[new] & prior).bit_count()
    assert min(cuts[s] for s in range(1 << 11) if 2 <= s.bit_count() <= 10) == 8


def check_cap(rows):
    # Subdivide A0--A1 with the temporary B-column numbered 5.
    rows = [r | ({5} if i in (0, 1) else set()) for i, r in enumerate(rows)]
    columns = [{i for i, row in enumerate(rows) if j in row} for j in range(6)]
    outcomes = Counter()
    for triple in combinations(range(9), 3):
        a_labels = {i for i in triple if i < 6}
        b_labels = {i - 6 for i in triple if i >= 6}
        selected_b = set(range(3)) - b_labels
        direct = matching([columns[j] for j in set(range(6)) - selected_b],
                          set(range(6)) - a_labels) is not None
        reverse = any(matching([rows[i] for i in sorted(a_labels) + [x] * 3],
                               set(range(6)) - b_labels) is not None for x in range(6))
        assert direct or reverse
        if not b_labels:
            assert reverse
        if len(b_labels) >= 2:
            assert direct
        outcomes[direct] += 1
    # All nine ports incoming at ordinary vertices: direct matching with one
    # B root owner exceptional, using each A once including the defect tail.
    assert any(matching([columns[j] for j in [3, 4, 5] + [x] * 3], set(range(6))) is not None
               for x in range(3))
    return outcomes


def main():
    caps = list(smallest_marked_caps())
    assert len(caps) == 7
    totals = Counter()
    for rows in caps:
        check_width(rows)
        totals.update(check_cap(rows))
    assert totals == {True: 539, False: 49}
    print("7 rooted caps with a designated defect; all 595 projective states extend")
    print("539 direct mixed matchings; 49 additional mixed states verified by reverse matching")


if __name__ == "__main__":
    main()
