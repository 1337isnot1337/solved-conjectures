"""Verify ternary currents at absorbed owners, including fixed direct legs on a defect cycle."""

from itertools import combinations, combinations_with_replacement, product


def star_words():
    # Bits indicate currents pointing out of the component at its terminals.
    # The center has four degree-five neighbors and owns terminal zero.
    leaf_states = [bits for bits in product((0, 1), repeat=5) if sum(bits) in (1, 4)]
    words = []
    for leaves in product(leaf_states, repeat=4):
        center_out = sum(1 - row[0] for row in leaves)
        for direct in (0, 1):
            if center_out + direct not in (1, 4):
                continue
            bits = [direct, *(bit for row in leaves for bit in row[1:])]
            assert (2 * sum(bits) - len(bits)) % 3 == 0
            words.append(sum(bit << i for i, bit in enumerate(bits)))
    assert len(words) == len(set(words))
    return words


def check_star(words):
    signatures = 0
    full = (1 << 17) - 1
    bridges = {sum(1 << j for j in range(i, i + 4)) for i in (1, 5, 9, 13)}
    for counts in combinations_with_replacement(range(5), 4):
        for direct in (0, 1):
            mask = direct
            for i, count in enumerate(counts):
                mask |= ((1 << count) - 1) << (1 + 4*i)
            size = mask.bit_count()
            if size in (0, 17):
                continue
            sums = {(2 * (word & mask).bit_count() - size) % 3 for word in words}
            exception = size in (1, 16) or mask in bridges or (full ^ mask) in bridges
            assert sums == ({1, 2} if exception else {0, 1, 2})
            signatures += 1
    for i, j in combinations(range(1, 17), 2):
        mask = 1 | (1 << i) | (1 << j)
        assert len({word & mask for word in words}) == 8
    return signatures


def cycle_attachment():
    # Cycle 0,...,10 meets the reversible path 12,11,13 via edge 0--11.
    # The fixed terminal at vertex 0 is a genuine external leg of an owner.
    internal = [(i, (i + 1) % 11) for i in range(11)] + [(0, 11), (12, 11), (11, 13)]
    degree = {v: sum(v in pair for pair in internal) for v in range(14)}
    tests = 0
    for pin, left_direct, right_direct in product((0, 1), repeat=3):
        # At each endpoint terminal index zero is its sole direct leg.
        left = (12, 0 if left_direct else 1)
        right = (13, 0 if right_direct else 1)
        terminals = {(v, i): 0 for v in range(14) for i in range(5 - degree[v])}
        terminals[(0, 0)] = pin
        terminals[(0, 1)] = pin
        # All three off-path incidences at 11 are coherent. At 0 the
        # attachment and the prescribed direct leg have the same direction.
        for i in range(5 - degree[11]):
            terminals[11, i] = 1 - pin
        for v in range(1, 11):
            for i in range(5 - degree[v]):
                terminals[v, i] = 0
        for v in (12, 13):
            for i in range(5 - degree[v]):
                terminals[v, i] = v % 2
        states = []
        for reverse in (0, 1):
            outgoing = {v: 0 for v in range(14)}
            for a, b in internal[:11]:
                outgoing[a] += 1
            outgoing[0 if pin else 11] += 1
            for a, b in internal[-2:]:
                outgoing[b if reverse else a] += 1
            terminals[left] = reverse
            terminals[right] = 1 - reverse
            for (v, i), bit in terminals.items():
                outgoing[v] += bit
            assert set(outgoing.values()) <= {1, 4}
            assert terminals[0, 0] == pin
            assert (2 * sum(terminals.values()) - len(terminals)) % 3 == 0
            states.append(dict(terminals))
        assert {p for p in states[0] if states[0][p] != states[1][p]} == {left, right}
        tests += 1
    return tests


if __name__ == '__main__':
    physical = star_words()
    print(f'{len(physical)} physical star words cover {check_star(physical)} marking types and every direct leg plus two-spoke prescription.')
    print(f'{cycle_attachment()} path orientations and terminal types preserve the fixed direct cycle leg.')
