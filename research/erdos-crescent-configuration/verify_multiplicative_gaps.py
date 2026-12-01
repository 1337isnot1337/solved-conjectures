#!/usr/bin/env python3
"""Exact checks for distance-gap partitions and the entropy cost."""

from collections import Counter
from itertools import combinations
from math import prod
from random import Random


def check(points):
    pairs = { (i,j):(x-u)**2+(y-v)**2
              for (i,(x,y)),(j,(u,v)) in combinations(enumerate(points),2)}
    freq = Counter(pairs.values())
    ds = sorted(freq)
    ends = [a for a,b in zip(ds,ds[1:]) if b > 4*a] + [ds[-1]]
    parts = [{i} for i in range(len(points))]
    total, lo = 0, 0
    for hi in ends:
        C = [{j for j in range(len(points)) if j == i or
              pairs[min(i,j),max(i,j)]<=hi} for i in range(len(points))]
        assert all(C[j]==c for c in C for j in c)
        parents = {frozenset(c) for c in C}
        marked = set()
        for c in parents:
            kids = [u for u in parts if u <= c]
            assert sum(map(len,kids))==len(c)
            big = max(kids,key=len)
            cost = len(c)-len(big)
            assert len(c)**len(c) >= 4**cost * prod(len(u)**len(u) for u in kids)
            marked.update(c-big)
        assert all(i in marked or j in marked for (i,j),d in pairs.items() if lo<d<=hi)
        total += len(marked)
        lo, parts = hi, parents
    assert len(parts)==1
    assert 4**total <= len(points)**len(points)
    return freq,len(ends)


for L in (4, 16, 1000, 10**100):
    hist,bands=check([(0,0),(0,2),(L,1),(L,3)])
    assert sorted(hist.values())==[1,2,3] and bands==2

rng = Random(217)
for _ in range(100):
    values = rng.sample(range(64),rng.randrange(4,25))
    points = [(sum((8**i)*((j>>i)&1) for i in range(6)),rng.randrange(3)) for j in values]
    check(points)
print("104 exact gap partition and merger-cost checks passed")
