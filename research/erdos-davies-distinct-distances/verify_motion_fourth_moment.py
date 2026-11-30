#!/usr/bin/env python3
"""Exact checks of the noncommutative energy bookkeeping, not the inverse theorem."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random

I = (Q(1), Q(0), Q(0), Q(0))


def mul(g, h):
    c,s,x,y = g
    d,t,u,v = h
    return (c*d-s*t, c*t+s*d, c*u-s*v+x, s*u+c*v+y)


def inv(g):
    c,s,x,y = g
    return (c,-s,-c*x-s*y,s*x-c*y)


def motion(p, q, u, v):
    x,y = q[0]-p[0],q[1]-p[1]
    a,b = v[0]-u[0],v[1]-u[1]
    r = x*x+y*y
    c,s = Q(x*a+y*b,r),Q(x*b-y*a,r)
    return (c,s,u[0]-c*p[0]+s*p[1],u[1]-s*p[0]-c*p[1])


def audit(A):
    distances = defaultdict(list)
    for p,q in permutations(A,2):
        distances[(p[0]-q[0])**2+(p[1]-q[1])**2].append((p,q))
    W = Counter()
    density = Q(0)
    for edges in distances.values():
        B = {motion(*edges[0],*edge) for edge in edges}
        assert len(B) == len(edges)
        assert all(mul(g,inv(g)) == I for g in B)
        R = Counter(mul(g,inv(h)) for g,h in product(B,repeat=2))
        direct = Counter(motion(*e,*f) for e,f in product(edges,repeat=2))
        assert R == direct
        E = sum(x*x for x in R.values())
        shift = inv(motion(*edges[0],*edges[-1]))
        B2 = {mul(g,shift) for g in B}
        assert R == Counter(mul(g,inv(h)) for g,h in product(B2,repeat=2))
        density += Q(E,len(B))
        W.update(R)
    assert sum(x*x for x in W.values()) <= len(A)*(len(A)-1)*density
    for (c,s,u,v), w in W.items():
        m = sum((c*x-s*y+u,s*x+c*y+v) in A for x,y in A)
        assert w == m*(m-1)


rng = Random(6574)
grid = list(product(range(-3,4),repeat=2))
for _ in range(240):
    audit(set(rng.sample(grid,rng.randrange(3,9))))
print("Checked energy and fourth-moment identities on 240 exact planar inventories.")
