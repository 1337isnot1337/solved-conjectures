#!/usr/bin/env python3
"""Exact checks of the cycle cases and the infinitesimal obstruction."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from sympy import Matrix

def norm(p):
    x,y = p
    return x*x+3*y*y

def minus(p,q):
    return p[0]-q[0],p[1]-q[1]

def circle_det(points):
    return Matrix([[1,*p,norm(p)] for p in points]).det()

def check_cycle(A,B,d,k):
    edges = [(p,q) for p in A for q in B if norm(minus(p,q)) == d]
    assert len(edges) == k
    assert all(sum(p in e for e in edges) == 2 for p in A+B)

r = [(2,0),(-1,1),(-1,-1)]
for s,d in [([(2,2),(-4,0),(2,-2)],12), ([(-2,2),(4,0),(-2,-2)],28)]:
    check_cycle(r,s,d,6)
    assert circle_det(r[1:]+[p for p in s if p[1]]) == 0
a,b = [(2,0),(-2,0)],[(0,1),(0,-1)]
check_cycle(a,b,7,4)
assert circle_det(a+b) != 0

# Reflected and axis-swapped version of the eight-point triangular-lattice coordinates,
# represented as (x, sqrt(3)*y) up to common scaling.
P = [(2,0),(0,2),(0,4),(5,5),(9,3),(7,1),(7,3),(4,2)]
classes = defaultdict(list)
for p,q in combinations(P,2):
    classes[norm(minus(p,q))].append((p,q))
assert sorted(map(len,classes.values()))==list(range(1,8))
top=next(edges for edges in classes.values() if len(edges)==7)
sums=[(p[0]+q[0],p[1]+q[1]) for p,q in top]
assert Matrix([minus(s,sums[0]) for s in sums[1:]]).rank()==2

pole=(F(1,2),F(2,3))
for p,q in combinations(P,2):
    u,v=minus(p,pole),minus(q,pole)
    I=lambda w: tuple(F(x,norm(w)) for x in w)
    assert norm(minus(I(u),I(v)))*norm(u)*norm(v)==norm(minus(p,q))
print("Exact 4-cycle, both 6-cycle cases, and Palasti checks passed")
