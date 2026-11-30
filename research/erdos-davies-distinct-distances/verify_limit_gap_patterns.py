#!/usr/bin/env python3
"""Exact audit of the finite limit classification on regular-polygon subsets."""
from itertools import combinations
from collections import Counter


def label(x, y, m):
    d = abs(x-y)
    return min(d,m-d)


def has_constant_pins(S, m):
    rows = [Counter(label(x,y,m) for y in S if y != x) for x in S]
    return all(row == rows[0] for row in rows)


def has_alternating_gaps(S, m):
    gaps = [(y-x)%m for x,y in zip(S,S[1:]+S[:1])]
    return all(gaps[i] == gaps[(i+2)%len(S)] for i in range(len(gaps)))


cases = good = 0
for m in range(3,14):
    for k in range(3,m+1):
        for S in combinations(range(m),k):
            cases += 1
            actual = has_constant_pins(S,m)
            assert actual == has_alternating_gaps(S,m)
            good += actual
print(f"Checked {cases} cyclic subsets; {good} had constant pinned chord laws.")
