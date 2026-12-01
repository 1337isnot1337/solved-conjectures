#!/usr/bin/env python3
"""Check the subset tail inequality on Palásti's eight-point crescent."""

from collections import Counter
from itertools import combinations

P = [(0, 2), (2, 0), (4, 0), (5, 5), (3, 9), (1, 7), (3, 7), (2, 4)]


def squared(p, q):
    return 3*(p[0]-q[0])**2+(p[1]-q[1])**2


freq = Counter(squared(p, q) for p, q in combinations(P, 2))
assert sorted(freq.values()) == list(range(1, 8))
checks = 0
for s in range(1, 9):
    for S in combinations(P, s):
        d = max((squared(p, q) for p, q in combinations(S, 2)), default=0)
        t = len(P)-s
        h = sum(all(squared(p,q)>d for q in S) for p in set(P)-set(S))
        mass = sum(j for x,j in freq.items() if x > d)
        assert h*s <= mass <= 3*t*(3*t+1)//2
        checks += 1
print(f"{checks} nonempty Palásti subsets checked exactly")
