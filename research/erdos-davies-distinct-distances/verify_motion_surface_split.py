#!/usr/bin/env python3
"""Audit the exact incidence clipping step for motion surfaces."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random


def rotation(p, q, u, v):
    x,y = q[0]-p[0],q[1]-p[1]
    a,b = v[0]-u[0],v[1]-u[1]
    r = x*x+y*y
    c,s = Q(x*a+y*b,r),Q(x*b-y*a,r)
    if c == 1:
        return None
    X,Y = u[0]-c*p[0]+s*p[1],u[1]-s*p[0]-c*p[1]
    h = (1-c)**2+s*s
    return (((1-c)*X-s*Y)/h,(s*X+(1-c)*Y)/h,s/(1-c))


def dot(poly, point):
    x,y,t = point
    return sum(co*x**i*y**j*t**k for co,i,j,k in poly)


def line(p, q, t):
    return ((p[0]+q[0]-t*(q[1]-p[1]))/2,
            (p[1]+q[1]+t*(q[0]-p[0]))/2, t)


rng = Random(6572026)
grid = list(product(range(-3,4),repeat=2))
mixed = 0
for i in range(200):
    A = set(rng.sample(grid,rng.randrange(4,9)))
    edges = list(permutations(A,2))
    motions = Counter()
    for (p,q),(u,v) in product(edges,repeat=2):
        if (p[0]-q[0])**2+(p[1]-q[1])**2 != (u[0]-v[0])**2+(u[1]-v[1])**2:
            continue
        g = rotation(p,q,u,v)
        if g is not None:
            assert line(p,u,g[2]) == g == line(q,v,g[2])
            motions[g] += 1

    if i % 4 == 0:
        poly = [(1,1,0,1)]
    elif i % 4 == 1:
        poly = [(1,2,0,0),(1,0,2,0),(-1,0,0,2)]
    elif i % 4 == 2:
        poly = [(1,1,1,0),(-1,0,0,1)]
    else:
        terms = [(a,b,c) for a,b,c in product(range(4),repeat=3) if a+b+c <= 3]
        poly = [(rng.choice([-2,-1,1,2]),*term) for term in rng.sample(terms,4)]
    d = max(a+b+c for _,a,b,c in poly)
    matches = list(product(A,repeat=2))
    contained = {(p,q) for p,q in matches
                 if all(dot(poly,line(p,q,Q(t))) == 0 for t in range(d+1))}
    totals = []
    for g, w in motions.items():
        if dot(poly,g) != 0:
            continue
        on = {(p,q) for p,q in matches if line(p,q,g[2]) == g}
        b, a = len(on & contained),len(on-contained)
        m = a+b
        assert w == m*(m-1)
        assert 0 <= w-b*(b-1) == a*(a-1+2*b)
        mixed += a > 0 and b > 0
        totals.append((m,a,b,w))
    assert sum(a for m,a,b,w in totals) <= d*(len(matches)-len(contained))
    M4 = sum(w*w for w in motions.values())
    for T in range(2,len(A)+1):
        assert sum(w for m,a,b,w in totals) <= (
            sum(b*(b-1) for m,a,b,w in totals) + 2*d*T*len(matches) + Q(M4,T*T))
assert mixed > 0
print(f"Checked 200 surface inventories, including {mixed} mixed-incidence motions.")
