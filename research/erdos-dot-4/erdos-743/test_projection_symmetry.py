#!/usr/bin/env python3
"""Exact countermodel to a general symmetry-transfer rule for partial interpolants."""
from itertools import product, permutations

ACTIVE=((0,1,3,2),(1,0,3,2))
TERM=((0,2),(0,1,2))   # Variables x,z for Q1; x,y,z for Q2.

def q(j, s):
    x,y,z,_=s
    return (x-z)*(2 if j==0 else x+x*y)

def partial(t, projected):
    return sum(q(j,s) for s in ACTIVE for j,U in enumerate(TERM)
               if all(t[i]==s[i] for i in (U if projected else range(4))))

def swap(t):
    return t[1],t[0],*t[2:]

assert set(map(swap,ACTIVE))==set(ACTIVE)
assert all(partial(t,False)==partial(swap(t),False) for t in product(range(4),repeat=4))
assert all(partial(t,False)==partial(t,True) for t in ACTIVE)
t=(0,2,3,1)
assert t in tuple(permutations(range(4))) and swap(t) not in ACTIVE
assert t not in ACTIVE
assert partial(t,False)==partial(swap(t),False)==0
assert (partial(t,True),partial(swap(t),True))==(-6,0)
print(f'Full interpolant symmetric on all 256 grid points; both interpolants agree on the active set.')
print(f'At permutations {t} and {swap(t)}, the projected values are -6 and 0.')
