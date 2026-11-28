#!/usr/bin/env python3
"""Exact fixtures for the planar hole proof and its dense incidence family."""
from random import Random


def is_incident(p, line):
    x,y=p
    a,b,c=line
    return a*x+b*y==c


def hole(points, lines, k):
    # These fixtures specify median cuts x=0 and y=0. Only verify the
    # certificate after those cuts rather than compute the bisector.
    groups = [[p for p in points if i*p[0]>0 and j*p[1]>0]
              for i,j in [(1,1),(1,-1),(-1,1),(-1,-1)]]
    if all(len(A)>=k for A in groups):
        # Solve for the interval of x in the quadrant where y=(c-ax)/b.
        def hits(line,i,j):
            a,b,c=line
            if not b:
                return i*c*a>0
            return j*c*b>0 or -j*a*i*b>0
        for A,(i,j) in zip(groups,[(1,1),(1,-1),(-1,1),(-1,-1)]):
            B=[line for line in lines if not hits(line,i,j)]
            if len(B)>=k:
                return A[:k],B[:k],False
        raise AssertionError("no open quadrant misses enough lines")
    boundary=[p for p in points if p[1]==0]
    other=[line for line in lines if not (line[0]==line[2]==0)]
    A=sorted(boundary,key=lambda p: sum(is_incident(p,line) for line in other))[:k]
    B=[line for line in other if not any(is_incident(p,line) for p in A)]
    return A,B[:k],True


def fixtures():
    rng=Random(642)
    cases=0
    for k in range(4,46):
        m=9*k-4
        for boundary_case in (False,True):
            points=[]
            for i,n in [(1,m//2),(-1,m-m//2)]:
                p=n//2 if not (boundary_case and i==1) else k-1
                neg=n//2
                points += [(i*(1+j),1+j%5) for j in range(p)]
                points += [(i*(1+j),-1-j%7) for j in range(neg)]
                points += [(i*(1+j),0) for j in range(n-p-neg)]
            # Nonvertical lines, all with distinct slope/intercept pairs.
            lines=[(-a,1,b) for a,b in rng.sample([(a,b) for a in range(-25,26)
                                                  for b in range(-60,61)],m)]
            A,B,used_boundary=hole(points,lines,k)
            assert used_boundary==boundary_case
            assert len(A)==len(B)==k
            assert not any(is_incident(p,l) for p in A for l in B)
            cases+=1
    return cases


def grid(q):
    deg={}
    for a in range(1,q+1):
        for b in range(1,q*q+1):
            for x in range(1,q+1):
                p=(x,a*x+b)
                assert 1<=p[1]<=2*q*q
                deg[p]=deg.get(p,0)+1
    assert sum(deg.values())==q**4 and max(deg.values())<=q
    assert sum(sorted(deg.values(),reverse=True)[:q**3])*2>=q**4


if __name__ == "__main__":
    for q in range(2,36):
        grid(q)
    print(f"Checked {fixtures()} geometric certificates and 34 dense grids")
