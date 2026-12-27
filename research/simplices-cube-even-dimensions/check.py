#!/usr/bin/env python3
"""Exact check of the simplices S with S in [-1,1]^n in nS. Rational arithmetic, no floating point.

A weighted simplex is a list of (vertex, weight). It is good if the weighted mean of the vertices is 0, the vertices
lie in the cube, and every barycentric coordinate function f_j satisfies f_j <= 1 on the cube.
"""
import sys
from fractions import Fraction as F

def inverse(M):
    n=len(M); A=[list(r)+[F(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        d=A[c][c]; A[c]=[x/d for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                m=A[r][c]; A[r]=[x-m*y for x,y in zip(A[r],A[c])]
    return [r[n:] for r in A]

def good(S):
    """Check all conditions directly from the vertices."""
    V=[v for v,_ in S]; w=[b for _,b in S]; N=len(S); n=N-1
    assert all(len(v)==n for v in V)
    if any(abs(x)>1 for v in V for x in v) or sum(w)!=1 or min(w)<=0: return False
    if any(sum(b*v[k] for v,b in S) for k in range(n)): return False
    W=inverse([[F(1)]+list(v) for v in V])                       # f_j(x) = W[0][j] + sum_k W[k][j] x_k
    return all(W[0][j]==w[j] for j in range(N)) and all(W[0][j]+sum(abs(W[k][j]) for k in range(1,N))<=1 for j in range(N))

def in_nS(S):
    """S has centroid 0 and [-1,1]^n is a subset of nS: every vertex of (1/n)cube has nonnegative barycentric coordinates."""
    V=[v for v,_ in S]; N=len(S); n=N-1
    if any(sum(v[k] for v in V) for k in range(n)): return False
    W=inverse([[F(1)]+list(v) for v in V])
    return all(W[0][j]-sum(abs(W[k][j]) for k in range(1,N))/n>=0 for j in range(N))

def split(S,j,p):
    """Splitting lemma: weight b of vertex j becomes p*b and (1-p)*b."""
    v,b=S[j]; t=-b*(2*p-1)/(1-b); assert abs(t)<=1
    return [(u+[t],c) for i,(u,c) in enumerate(S) if i!=j]+[(v+[F(1)],p*b),(v+[F(-1)],(1-p)*b)]

def uniform(S,N):
    """Split until all weights are 1/N."""
    while True:
        j=next((i for i,(_,b) in enumerate(S) if b!=F(1,N)),None)
        if j is None: return S
        S=split(S,j,F(1,N)/S[j][1])

def seed(N):
    """Seven points in the 6-cube with weights (A,A,1,1,1,1,1)/N, A=(N-5)/2."""
    a=F(N-5,2*N); b=d=F(1,N); x=4*a-1; y=2*a; s=1-4*d; p=d/(2*a); q=2*d-(1-2*d)*p; o=F(1); z=F(0)
    R=[([-o,x,o,p,q,-p],a),([o,-o,-x,p,q,p],a),([-o,x,-o,-o,o,o],b),([o,o,-x,-o,o,-o],b),
       ([o,o,-x,o,-s,o],b),([-o,x,-o,o,-s,-o],b),([z,y,-y,-o,-o,z],d)]
    return [([F(t) for t in v],w) for v,w in R]

if __name__=='__main__':
    top=int(sys.argv[1]) if len(sys.argv)>1 else 24
    print('seed N=7 good:',good(seed(7))); assert not good(seed(7))
    for N in range(9,202,2): assert good(seed(N)),N
    print('seeds for odd N from 9 to 201: all good')
    for n in range(1,top+1):
        N=n+1
        if n%2: S=uniform([([F(1)],F(1,2)),([F(-1)],F(1,2))],N)
        elif n>=8: S=uniform(seed(N),N)
        else: continue
        assert good(S) and in_nS(S),n
        print('n =',n,': S in cube in nS verified',flush=True)
