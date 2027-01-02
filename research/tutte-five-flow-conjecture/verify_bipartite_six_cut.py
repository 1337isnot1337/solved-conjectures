#!/usr/bin/env python3
"""Exact six-port evaluation ranks and the surviving one-factorization tensors."""

from collections import Counter
from itertools import combinations, permutations, product
from math import gcd

from verify_connected_seven_port import indicator, partitions


def normalize(row):
    inverse = pow(row[0], -1, 5)
    return tuple(value * inverse % 5 for value in row)


def rank(rows):
    pivots = {}
    for row in rows:
        values = list(row)
        for column in range(len(values)):
            if not values[column]:
                continue
            if column not in pivots:
                pivots[column] = values
                break
            pivot = pivots[column]
            a, b = pivot[column], values[column]
            values = [a * x - b * y for x, y in zip(values, pivot)]
            common = gcd(*values)
            if common > 1:
                values = [x // common for x in values]
    return len(pivots)


def matching_traces(balanced):
    if balanced:
        choices = [set()] + [{i, j} for i in range(3) for j in range(3, 6)]
    else:
        choices = list(map(set, combinations(range(6), 2)))
    result = set()
    for first, second in product(choices, repeat=2):
        # Sign change and common rescaling of two (1,1,-2) matching flows.
        result.add(normalize([(1 + (i in first) + (i in second))
                              * (-1 if balanced and i < 3 else 1)
                              for i in range(6)]))
    return result


def main():
    states = [(1, *tail) for tail in product(range(1, 5), repeat=5)
              if (1 + sum(tail)) % 5 == 0]
    parts = partitions(6)
    rows = {state: [indicator(state, partition) for partition in parts]
            for state in states}
    assert len(states) == 205 and len(parts) == 41 and rank(rows.values()) == 40
    balanced = matching_traces(True)
    tripods = {state for state in states if sum(state[:3]) % 5 == 0}
    assert len(balanced) == 37 and len(tripods) == 36
    assert rank(rows[s] for s in balanced) == rank(rows[s] for s in balanced | tripods) == 24
    uniform = matching_traces(False)
    pairs = [p for p in parts if len(p) == 3]
    pair_rows = [[indicator(s, p) for p in pairs] for s in states]
    assert len(uniform) == 75 and rank(rows[s] for s in uniform) == 25
    assert len(pairs) == rank(pair_rows) == 15
    assert not any(indicator(s, p) for s in uniform for p in pairs)
    factorizations = [tuple(factors) for factors in combinations(pairs, 5)
                      if len(set().union(*factors)) == 15]
    signatures = set()
    for factors in factorizations:
        sig = tuple(sum((-1 if p in factors else 1) * value
                        for p, value in zip(pairs, row)) for row in pair_rows)
        assert Counter(sig) == {0: 165, 2: 40}
        assert all(sig[i] == 2 for i, s in enumerate(states)
                   if sorted(Counter(s).values()) == [3, 3])
        for pairing in pairs:
            through_tree = sum(value for value, state in zip(sig, states)
                               if all((state[i] + state[j]) % 5 for i, j in pairing))
            assert through_tree == (0 if pairing in factors else 24)
        signatures.add(sig)
    assert len(factorizations) == len(signatures) == 6
    factor = {frozenset(map(frozenset, p)) for p in factorizations[0]}
    orbit = Counter(frozenset(frozenset(frozenset(perm[i] for i in edge)
                                        for edge in pair) for pair in factor)
                    for perm in permutations(range(6)))
    assert len(orbit) == 6 and set(orbit.values()) == {120}
    print('205 traces; ranks 24, 25, 40; six tensors with 40 positive entries; 120 stabilizing wirings each.')


if __name__ == '__main__':
    main()
