"""Exhaust the smallest simple bipartite quintic interiors, up to root-preserving isomorphism."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations


def smallest_caps():
    # There are seven A and six B vertices. Each A has two nonneighbors in B.
    # The two B root owners are 4,5. Row order forgets the names of the A vertices.
    pairs = tuple(combinations(range(6), 2))
    orders = [a + b for a in permutations(range(4)) for b in permutations((4, 5))]
    seen = set()
    for missing in combinations_with_replacement(pairs, 7):
        degrees = Counter(v for pair in missing for v in pair)
        if [degrees[i] for i in range(6)] != [2, 2, 2, 2, 3, 3] or missing in seen:
            continue
        for order in orders:
            renamed = [tuple(sorted((order[i], order[j]))) for i, j in missing]
            seen.add(tuple(sorted(renamed)))
        yield [set(range(6)) - set(pair) for pair in missing]


def min_nontrivial_cut(rows):
    # Every ordinary vertex has full physical degree five, including any port.
    num_a = len(rows)
    n = num_a + 1 + max(max(row) for row in rows)
    neighbors = [0] * n
    for i, row in enumerate(rows):
        for j in row:
            neighbors[i] |= 1 << (num_a + j)
            neighbors[num_a + j] |= 1 << i
    widths = [0] * (1 << n)
    best = 5 * n
    for shore in range(1, 1 << n):
        bit = shore & -shore
        i = bit.bit_length() - 1
        prior = shore ^ bit
        widths[shore] = widths[prior] + 5 - 2 * (neighbors[i] & prior).bit_count()
        if 2 <= shore.bit_count() < n:
            best = min(best, widths[shore])
    return best


def matching(slots, available):
    """Return the distinct column chosen at every slot, or None."""
    column_owner = {}

    def augment(slot, visited):
        for column in slots[slot].intersection(available) - visited:
            visited.add(column)
            if column not in column_owner or augment(column_owner[column], visited):
                column_owner[column] = slot
                return True
        return False

    for slot in range(len(slots)):
        if not augment(slot, set()):
            return None
    assigned = [None] * len(slots)
    for column, slot in column_owner.items():
        assigned[slot] = column
    return assigned


def realizes(rows, target):
    # Port labels 0..6 in A; 7 and 8 stand for B owners 4 and 5.
    b_ports = {4, 5}
    ar = set(target).intersection(range(7))
    br = {j - 3 for j in target if j >= 7}
    cols = set(range(6))
    if target and not br:
        # Reverse matching goes B -> A. Outside A owners get their root edge.
        for x in range(7):
            labels = sorted(ar) + [x] * 3
            witnesses = matching([rows[i] for i in labels], cols)
            if witnesses is not None:
                degrees = Counter(labels)
                assert all(degrees[i] + (i not in ar) in (1, 4) for i in range(7))
                assert set(witnesses) == cols
                return True
        return False
    if target:
        # Direct matching goes A -> B after reserving the selected ports.
        labels = sorted(set(range(7)) - ar)
        return matching([rows[i] for i in labels], cols - (b_ports - br)) is not None
    # The pure trace uses one exceptional B, with the two B ports already selected.
    for x in b_ports:
        labels = sorted(cols - b_ports) + [x] * 3
        slots = [{i for i, row in enumerate(rows) if j in row} for j in labels]
        if matching(slots, set(range(7))) is not None:
            return True
    return False


def sharp_example():
    # Ordinary interior K5,3 plus K3,4 and six joining wires. The root
    # completes to degree five at A0,A1,A2,A3,A5,A6,A7 and B3,B4.
    rows = [{0, 1, 2} for _ in range(5)] + [set(range(3, 7)) for _ in range(3)]
    for i, j in [(0, 3), (1, 4), (2, 5), (3, 6), (4, 5), (4, 6)]:
        rows[i].add(j)
    assert [5 - len(row) for row in rows] == [1, 1, 1, 1, 0, 1, 1, 1]
    assert [5 - sum(j in row for row in rows) for j in range(7)] == [0, 0, 0, 1, 1, 0, 0]
    assert min_nontrivial_cut(rows) == 8
    assert matching(rows[3:], {0, 1, 2, 5, 6}) is None
    # The seven B -> A edges are encoded in order B0,...,B6.
    recipient = [0, 0, 0, 0, 1, 2, 4]
    assert all(j in rows[i] for j, i in enumerate(recipient))
    assert Counter(recipient) == {0: 4, 1: 1, 2: 1, 4: 1}


def main():
    profiles = Counter()
    for rows in smallest_caps():
        width = min_nontrivial_cut(rows)
        profiles[width] += 1
        if width >= 8:
            for triple in combinations(range(7), 3):
                assert matching([rows[i] for i in range(7) if i not in triple], set(range(4))) is not None
            for target in [()] + list(combinations(range(9), 3)):
                assert realizes(rows, target), (rows, target)
    eligible = sum(n for width, n in profiles.items() if width >= 8)
    assert profiles == {8: 14}
    sharp_example()
    print("16-vertex example: width 8, direct matching fails, one exception succeeds")
    print(f"{sum(profiles.values())} isomorphism classes; widths {dict(sorted(profiles.items()))}")
    print(f"{eligible} eligible caps, {85 * eligible} successful projective prescriptions")


if __name__ == "__main__":
    main()
