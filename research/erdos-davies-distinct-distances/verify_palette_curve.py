#!/usr/bin/env python3
"""Exact checks of palette cancellation and the leading determinant."""
from fractions import Fraction
from math import comb
from random import Random


def product_coeff(values, k):
    v = [1] + [0]*k
    for x in values:
        for j in range(k,0,-1):
            v[j] += x*v[j-1]
    return v


def quotient(num, den, k):
    p,q = product_coeff(num,k),product_coeff(den,k)
    a = [1]
    for j in range(1,k+1):
        a.append(p[j]-sum(q[i]*a[j-i] for i in range(1,j+1)))
    return a


def determinant(M):
    M = [list(map(Fraction,row)) for row in M]
    ans = 1
    for j in range(len(M)):
        i = next((i for i in range(j,len(M)) if M[i][j]), None)
        if i is None:
            return 0
        if i != j:
            M[i],M[j] = M[j],M[i]
            ans = -ans
        pivot = M[j][j]
        ans *= pivot
        for i in range(j+1,len(M)):
            u = M[i][j]/pivot
            for k in range(j+1,len(M)):
                M[i][k] -= u*M[j][k]
            M[i][j] = 0
    return ans


rng = Random(1182657)
for i in range(400):
    n = rng.randrange(3,15)
    p = (rng.randrange(-10,11),rng.randrange(-10,11))
    q = [tuple(rng.randrange(-10,11) for _ in range(2)) for _ in range(n)]
    U = {(x-p[0])**2+(y-p[1])**2 for x,y in q}
    U.discard(0)
    s = rng.randrange(0,min(7,n,len(U)+1))
    S = (U-set(rng.sample(sorted(U),rng.randrange(s+1)))) | {
        1000+j for j in range(rng.randrange(s+1))}
    k = 2*s+1
    v = quotient(S,U,k)
    assert v == quotient(S-U,U-S,k)
    assert determinant([[v[1+a+b] for b in range(s+1)] for a in range(s+1)]) == 0
    S |= U
    deg = len(S-U)
    assert quotient(S,U,deg+1)[deg+1] == 0
    lead = lambda j: (-1)**j*comb(n+j-1,j)
    assert determinant([[lead(1+a+b) for b in range(s+1)] for a in range(s+1)]) != 0
print("Verified 400 exact palette and leading-minor inventories.")
