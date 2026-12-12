#!/usr/bin/env python3
"""Exact matching evaluations and six Kempe transfers on an opened anomalous edge."""

from itertools import combinations, permutations, product

from verify_bipartite_six_cut import indicator, normalize, partitions, rank


def matching_rows(left_ports):
    right = range(left_ports, 6)
    seam_imbalance = (2 * left_ports - 4) // 3
    first, second = [], []
    for right_count in range(len(right) + 1):
        for seam_count, choices in [(2, first), (1, second)]:
            left_count = seam_imbalance + right_count - seam_count
            if left_count not in range(left_ports + 1):
                continue
            if left_ports == 2 and right_count > 2:
                continue
            for a in combinations(range(left_ports), left_count):
                for b in combinations(right, right_count):
                    choices.append(set(a + b))
    return {normalize([(1 if i < left_ports else -1)
                       * (1 + (i in one) + (i in two)) for i in range(6)])
            for one in first for two in second}


def pairing(edges):
    return frozenset(frozenset(edge) for edge in edges)


def verify_transfers():
    # Port colors red, blue, green have codes 0,1,2. Port 5 is in B;
    # ports 6,7 in A are the opposing halves to be rejoined.
    colors = (0, 0, 1, 1, 2, 2, 2, 2)
    weights = (1, 1, 3)
    # Subtract from the first color and add to the next in RB, BG, GR order.
    # Each string lists one shift per path in the path orders defined below.
    shifts = [("02", "004", "000"), ("02", "040", "000"),
              ("03", "000", "010"), ("02", "404", "000"),
              ("02", "440", "000"), ("03", "000", "110")]
    base = pairing(((0, 1), (2, 3), (4, 5)))
    pairings = [pairing(p) for p in partitions(6) if len(p) == 3]
    configurations = 0
    for bperm, gperm, hperm in product(permutations((2, 3)),
                                       permutations((4, 6, 7)),
                                       permutations((4, 6, 7))):
        paths = ([(0, bperm[0]), (1, bperm[1])],
                 [(5, gperm[0]), (2, gperm[1]), (3, gperm[2])],
                 [(5, hperm[0]), (0, hperm[1]), (1, hperm[2])])
        red_blue_switch = pairing(((0, bperm[1]), (1, bperm[0]), (4, 5)))
        neighbors = set()
        for rule in shifts:
            changes = [tuple(map(int, code)) for code in rule]
            # Zero also covers every closed component. This tests all overlaps.
            assert all((weight + x - y) % 5 for c, weight in enumerate(weights)
                       for x in (0, *changes[c - 1]) for y in (0, *changes[c]))
            values = [weights[c] for c in colors]
            for c, (family, steps) in enumerate(zip(paths, changes)):
                for ends, step in zip(family, steps):
                    for i in ends:
                        values[i] += step if colors[i] == (c + 1) % 3 else -step
            if sum(values[6:]) % 5:
                continue
            values[5] = -values[5]
            match = [p for p in pairings if all((values[i] + values[j]) % 5 == 0
                                                for i, j in p)]
            if base in match and len(match) == 2:
                neighbors.update(p for p in match if p != base)
        assert red_blue_switch in neighbors
        assert all(any(edge in neighbor for neighbor in neighbors) for edge in base)
        configurations += 1
    assert configurations == 72


def main():
    states = [(1, *tail) for tail in product(range(1, 5), repeat=5)
              if (1 + sum(tail)) % 5 == 0]
    parts = partitions(6)
    rows = {s: [indicator(s, p) for p in parts] for s in states}
    split = matching_rows(2)
    assert len(split) == 54 and rank(rows[s] for s in split) == 36
    for b in range(2, 6):
        tripods = {s for s in states if (s[0] + s[1] + s[b]) % 5 == 0}
        assert rank(rows[s] for s in split | tripods) == 36
    uneven = matching_rows(5)
    pairs = [p for p in parts if len(p) == 3]
    assert len(uneven) == 50 and rank(rows[s] for s in uneven) == 25
    assert not any(indicator(s, p) for s in uneven for p in pairs)
    verify_transfers()
    print('54 rows of rank 36, 50 rows of rank 25; all 72 Kempe path configurations pass.')


if __name__ == '__main__':
    main()
