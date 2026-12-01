#!/usr/bin/env python3
"""Sanity-check the trilateration reduction on exact edge masks."""

from collections import Counter
from itertools import combinations
from random import Random


def rounds(n, missing, *, small=False):
    neighbors = [set() for _ in range(n)]
    for i, j in missing:
        neighbors[i].add(j)
        neighbors[j].add(i)
    m = n//4
    assert len(missing) <= m*(m+1)//2
    assert max(map(len, neighbors)) <= 3*m
    pool = [i for i, a in enumerate(neighbors) if small or 6*len(a) <= n]
    anchors = []
    for _ in range(3):
        i = next(i for i in pool if i not in anchors and not (neighbors[i] & set(anchors)))
        anchors.append(i)
    current = set(anchors)
    sizes = [len(current)]
    while len(current) < n:
        new = {i for i in range(n) if i not in current and len(current-neighbors[i])>=3}
        assert new
        current |= new
        sizes.append(len(current))
    return sizes


rng = Random(217)
for n in (48, 49, 80, 100, 200):
    m = n//4
    universe = list(combinations(range(n),2))
    for _ in range(40):
        missing = rng.sample(universe, m*(m+1)//2)
        assert len(rounds(n, missing)) <= 3
    # Concentrate rejected edges in a high-degree cut, near the degree cap.
    cut = [(i,j) for i in range(n) for j in range(n) if 0<=i<n//8 and n//8<=j<3*m+n//8]
    missing = rng.sample(cut, m*(m+1)//2)
    assert len(rounds(n, missing)) <= 3

palasti = [(0,2),(2,0),(4,0),(5,5),(3,9),(1,7),(3,7),(2,4)]
lengths = {(i,j):3*(a-c)**2+(b-d)**2
           for (i,(a,b)),(j,(c,d)) in combinations(enumerate(palasti),2)}
freq = Counter(lengths.values())
assert sorted(freq.values()) == list(range(1,8))
discard = [ij for ij,v in lengths.items() if freq[v] <= 2]
print("205 synthetic masks passed; Palasti rounds:", rounds(8,discard,small=True))
