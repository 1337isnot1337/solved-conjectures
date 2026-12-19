#!/usr/bin/env python3
"""Exact Heawood checks for overlapping isolated degree-two stars."""
from collections import Counter
from itertools import product

from verify_disjoint_star_retract import HEAWOOD, find_cycle


def assignments(capacities, prefix=()):
    if not any(capacities):
        yield prefix
        return
    for i, room in enumerate(capacities):
        if room:
            rest = list(capacities)
            rest[i] -= 1
            yield from assignments(tuple(rest), prefix + (i,))


def audit(stars, duplicates):
    edges = HEAWOOD + duplicates
    pieces = []
    extra = []
    order = 14
    for u, centers in stars:
        leaves = tuple(range(order, order + centers + 1))
        order += centers + 1
        middle = (u,) if centers == 1 else (u, order)
        order += centers - 1
        for j, v in enumerate(middle):
            extra.extend(((leaves[j], v), (v, leaves[j + 1])))
        indices = tuple(i for i, e in enumerate(edges) if u in e)
        capacities = (2, 2) if centers == 1 else (2, 1, 2)
        assert len(indices) == sum(capacities)
        pieces.append((u, leaves, indices, tuple(assignments(capacities))))
    counts = Counter()
    assert order == 22
    for choices in product(*(piece[3] for piece in pieces)):
        endpoint = {}
        for (u, leaves, indices, _), choice in zip(pieces, choices):
            for edge_idx, leaf_idx in zip(indices, choice):
                endpoint[edge_idx, u] = leaves[leaf_idx]
        physical = extra + [
            (endpoint.get((i, u), u), endpoint.get((i, v), v))
            for i, (u, v) in enumerate(edges)
        ]
        if len({tuple(sorted(e)) for e in physical}) != len(physical):
            counts['nonsimple'] += 1
            continue
        assert len(physical) == 31
        if find_cycle(order, physical, 4):
            counts['C4'] += 1
        else:
            assert find_cycle(order, physical, 8), (stars, duplicates, choices)
            counts['C8'] += 1
    return counts


def main():
    triple = audit(((0, 2), (7, 2)), ((0, 7), (0, 7)))
    fork = audit(((0, 2), (7, 1), (8, 1)), ((0, 7), (0, 8)))
    assert triple == {'C4': 408, 'C8': 384, 'nonsimple': 108}
    assert fork == {'C4': 432, 'C8': 512, 'nonsimple': 136}
    print('Triple support:', dict(triple))
    print('Fork support:', dict(fork))


if __name__ == "__main__":
    main()

