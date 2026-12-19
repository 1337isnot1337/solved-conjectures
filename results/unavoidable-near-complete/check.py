"""Exact small checks for the pair transfer and the common-link estimate."""

from itertools import combinations, combinations_with_replacement
from math import comb


def check_pairs():
    n = 6
    pairs = list(combinations(range(n), 2))
    masks = {}
    for r in range(3, n+1):
        cliques = list(combinations(range(n), r))
        masks[r] = [sum(1 << pairs.index(e) for e in combinations(S, 2))
                    for S in cliques]

    trials = 0
    for graph in range(1 << len(pairs)):
        for r, blocks in masks.items():
            # A missing r-set must avoid all pairs of the unavoidable graph.
            allowed_missing = [block for block in blocks if block & graph == 0]
            union = 0
            for block in allowed_missing:
                union |= block
            assert union & graph == 0
            size = len(blocks)-len(allowed_missing)
            assert size*comb(r, 2) >= graph.bit_count()*comb(n-2, r-2)
            # Every allowed missing edge is recovered from its pair shadow.
            assert [b for b in blocks if b & union == b] == allowed_missing
            trials += 1
    return trials


def check_classes():
    trials = 0
    for a in range(2, 12):
        for b in range(1, 7):
            for seq in combinations_with_replacement(range(a+1), b):
                d = sum(seq)
                for s in range(1, d//(2*b)+1):
                    # Every possible degree multiset of b tuples into a vertices.
                    count = sum(comb(x, s) for x in seq)
                    assert count*(a*b)**(2*s) >= b*comb(a, s)*d**(2*s)
                    trials += 1
    return trials


if __name__ == "__main__":
    print("Pair transfers", check_pairs())
    print("Common links", check_classes())
