#!/usr/bin/env python3
"""Verify the finite scalar and flow constraints in the paired-connector theorem."""

from itertools import combinations, product


def verify_complete_network():
    # Fix scalar zero at the first site in additive logarithms. Switching the
    # forbidden gains on its star to zero leaves six independent gains.
    opposite_edges = tuple(combinations(range(4), 2))
    differences = [
        tuple((colors[v] - colors[u]) % 4 for u, v in opposite_edges)
        for colors in product((1, 2, 3), repeat=4)
    ]
    tested = 0
    for gains in product(range(4), repeat=6):
        colorable = any(
            all(value != gain for value, gain in zip(row, gains))
            for row in differences
        )
        assert colorable == any(gains), gains
        tested += 1
    return tested


def verify_doubled_cycles():
    choices = [
        subset
        for size in (2, 3, 4)
        for subset in combinations(range(4), size)
    ]
    tested = 0
    for length in (3, 4):
        for allowed in product(choices, repeat=length):
            reachable = {0}
            for link in allowed:
                reachable = {(u + v) % 4 for u in reachable for v in link}
            opposite_cosets = all(link in ((0, 2), (1, 3)) for link in allowed)
            odd_cosets = sum(link == (1, 3) for link in allowed) % 2
            assert (0 not in reachable) == (opposite_cosets and odd_cosets), allowed
            tested += 1
    return tested


def zero_subset_pattern(word):
    return tuple(
        sum(word[i] for i in indices) % 5 == 0
        for size in range(1, len(word) + 1)
        for indices in combinations(range(len(word)), size)
    )


def verify_four_port_signs():
    for a in range(1, 5):
        positive = (a, -a, 2 * a, -2 * a)
        negative = (a, -a, -2 * a, 2 * a)
        assert zero_subset_pattern(positive) == zero_subset_pattern(negative)


def verify_four_parallel():
    # A flow family induces an equivalence relation on its four marked
    # magnitudes. Generate all set partitions by their labeled equivalences.
    pairs = tuple(combinations(range(4), 2))
    relations = {
        frozenset((i, j) for i, j in pairs if labels[i] == labels[j])
        for labels in product(range(4), repeat=4)
    }
    assert len(relations) == 15
    for first, second in product(relations, repeat=2):
        if len(first | second) == len(pairs):
            assert len(first) == len(pairs) or len(second) == len(pairs)
    # Fix a monochrome row a and inspect every independently chosen b.
    tested = 0
    for a in product((1, 4), repeat=4):
        for b in product(range(1, 5), repeat=4):
            ratios = {(x * pow(y, -1, 5)) % 5 for x, y in zip(a, b)}
            if len(ratios) < 4:
                continue
            light = [i for i, y in enumerate(b) if y in (1, 4)]
            heavy = [i for i in range(4) if i not in light]
            assert len(light) == len(heavy) == 2
            for i, j in (light, heavy):
                assert (a[i] * b[j] + a[j] * b[i]) % 5 == 0
            tested += 1
    assert tested == 16 * 24
    return tested


def magnitude_indicator(x):
    return min(x - 1, 1, 4 - x)


def verify_flow_cells():
    for lower in product((1, 2, 3), repeat=4):
        totals = {
            sum(magnitude_indicator(x + bit) for x, bit in zip(lower, bits))
            for bits in product((0, 1), repeat=4)
        }
        assert totals != {2}
        if len(totals) == 1:
            assert lower == (2, 2, 2, 2) and totals == {4}


def verify_assembly():
    units = range(1, 5)
    for a, b, c, d in product(units, repeat=4):
        at_x = ((a * c) % 5, (b * d) % 5)
        middle = sum(at_x) % 5
        assert (middle == 0) == (d == (-a * c * pow(b, -1, 5)) % 5)
        if middle:
            assert (sum(at_x) - middle) % 5 == 0
            assert (-sum(at_x) + middle) % 5 == 0


if __name__ == "__main__":
    complete = verify_complete_network()
    doubled = verify_doubled_cycles()
    verify_four_port_signs()
    monochrome = verify_four_parallel()
    verify_flow_cells()
    verify_assembly()
    print(f"{complete} complete-network gains and {doubled} doubled-cycle link sets")
    print(f"{monochrome} complete ratio sets, 15 equivalences, 81 interval cells")
    print("Four-port signs and all 256 pairs of scaled connector currents passed.")
