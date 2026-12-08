#!/usr/bin/env python3
"""Exact checks for the sparse-middle bounds and canonical carry masses."""
from fractions import Fraction
from random import Random
from verify_two_line_modular_words import plane

def inequalities():
    for n in range(6,1001):
        p=Fraction(7*n,16)
        assert p*(2*n+1-p)/2 > (Fraction(n,3)-1)*(n+1)
        for w in (Fraction(15*n,32), n-2):
            d=Fraction(n,3)
            assert (n+1)*w*(w+2-d-n)/n+n*(d-1)<-Fraction(n,64)
    print('Both packing/convexity inequalities verified exactly for orders 6 through 1000.')

def coverage_words(p,n,d):
    I,L=plane(p,n)
    B=n//d
    rng=Random(723)
    middle=[]
    check=0
    for ell in range(0,n*n+n,n):
        for i in range(1,n):
            m=ell+i
            z0=[0]*(n*n)
            for x in rng.sample(L[ell],d-1):
                z0[x]=1
            for x in rng.sample(L[m],d-1):
                z0[x]=-1
            f=[sum(z0[x] for x in row) for row in L]
            f[ell]-=d
            f[m]+=d
            assert set(f)<={-1,0,1}
            jlists=[list(range(j*n,(j+1)*n)) for j in range(n+1)]
            nmin=max(sum(f[j]==1 for j in block) for block in jlists)
            for w in (nmin, n//2,n-nmin):
                g0=set(j for j,v in enumerate(f) if v==-1)
                for block in jlists:
                    g0.update(rng.sample([j for j in block if f[j]==0],
                                         w-sum(j in g0 for j in block)))
                g=set(j for j,v in enumerate(f) if v==1)|{j for j in g0 if f[j]==0}
                t0=[sum(j in g0 for j in row) for row in I]
                t=[sum(j in g for j in row) for row in I]
                assert all((x-y)%d==0 for x,y in zip(t,t0))
                assert sum(((x-y)//d)%B for x,y in zip(t,t0))==n*B
                assert sum(((y-x)//d)%B for x,y in zip(t,t0))==n*B
                for u in (t,t0):
                    a=sum(d<=x<n for x in u)
                    s=sum(x>=n for x in u)
                    assert s+a>=n and 16*a>=n
                    middle.append(a)
                check+=1
    print(f'AG(2,{n}), d={d}: {check} two-line realizations, '
          f'least observed middle count over both orientations {min(middle)}.')

if __name__=='__main__':
    inequalities()
    for p,n,d in ((2,8,2),(3,9,3),(2,16,2),(2,16,4),(3,27,9)):
        coverage_words(p,n,d)
