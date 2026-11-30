#!/usr/bin/env python3
"""Exact checks of the motion-to-segment counting identities, not of the asymptotic bound."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random


def audit(A):
    ans = Counter()
    translations = Counter()
    by_center = Counter()
    D = Counter()
    lengths = defaultdict(list)
    for a,b in permutations(A,2):
        u,v = (b[0]-a[0], b[1]-a[1])
        D[u,v] += 1
        lengths[u*u+v*v].append((a,u,v))
    for d, edges in lengths.items():
        for (p,u,v),(w,x,y) in product(edges,repeat=2):
            c,s = Q(u*x+v*y,d), Q(u*y-v*x,d)
            a,b = w[0]-c*p[0]+s*p[1],w[1]-s*p[0]-c*p[1]
            ans[c,s] += 1
            translations[c,s,a,b] += 1
            if (c,s)!=(1,0):
                h=(1-c)**2+s*s
                center=((a*(1-c)-b*s)/h,(a*s+b*(1-c))/h)
                by_center[center] += 1
    assert sum(ans.values()) == sum(len(E)**2 for E in lengths.values())
    energy = sum(x*x for x in D.values())
    for (c,s), total in ans.items():
        assert total == sum(k*D.get((c*u-s*v,s*u+c*v),0) for (u,v),k in D.items())
        assert total <= energy
    for (c,s,a,b), total in translations.items():
        m=sum((c*x-s*y+a,s*x+c*y+b) in A for x,y in A)
        assert total == m*(m-1)
    isofree=all(len({(x-a)**2+(y-b)**2 for x,y in A if (x,y)!=(a,b)})==len(A)-1
                for a,b in A)
    if isofree:
        assert not (set(by_center)&A)
    return isofree


rng=Random(657)
grid=list(product(range(-4,5),repeat=2))
iso=0
for _ in range(400):
    iso += audit(set(rng.sample(grid,rng.randrange(3,10))))
print(f"Checked 400 exact motion inventories ({iso} isosceles-free).")
