#!/usr/bin/env python3
"""Exact checks of two-line balanced ternary words."""
from itertools import combinations, product
from math import comb
POLY={4:(1,1),8:(1,1,0),9:(1,0),16:(1,1,0,0),27:(2,2,0)}

def add(a,b,p,q):
    out,scale=0,1
    while a or b:
        out+=scale*((a+b)%p)
        a//=p;b//=p;scale*=p
    return out

def mul(a,b,p,q):
    red=POLY[q]
    m=len(red)
    A=[a//p**i%p for i in range(m)]
    B=[b//p**i%p for i in range(m)]
    C=[0]*(2*m-1)
    for i in range(m):
        for j in range(m):
            C[i+j]+=A[i]*B[j]
    for i in range(2*m-2,m-1,-1):
        for j,f in enumerate(red):
            C[i-m+j]-=C[i]*f
    return sum((C[i]%p)*p**i for i in range(m))

def plane(p,n):
    assert all(len({mul(a,b,p,n) for b in range(n)})==n for a in range(1,n))
    P=list(product(range(n),repeat=2))
    I=[tuple(i*n+add(y,mul(i,x,p,n),p,n) for i in range(n))+(n*n+x,)
       for x,y in P]
    L=[[] for _ in range(n*(n+1))]
    for q, lines in enumerate(I):
        for l in lines:
            L[l].append(q)
    return I,L

def check(p,n,d,exhaustive):
    I,L=plane(p,n)
    B,k=n//d,d-1
    pairs=((i*n+j,i*n+h) for i in range(n+1) for j in range(n)
           for h in range(n) if j!=h) if exhaustive else [(0,1),(n*n,n*n+1)]
    seen=set()
    for l,m in pairs:
        aa=list(combinations(L[l],k))
        bb=list(combinations(L[m],k))
        seeds=product(aa,bb) if exhaustive else zip(aa[:12],reversed(bb[-12:]))
        for pp,mm in seeds:
            z0=[0]*(n*n)
            for q in pp:z0[q]=1
            for q in mm:z0[q]=-1
            f=[sum(z0[q] for q in row) for row in L]
            f[l]-=d
            f[m]+=d
            assert f[l]==-1 and f[m]==1 and set(f)<={-1,0,1}
            assert all(sum(f[i*n:(i+1)*n])==0 for i in range(n+1))
            z=[B*v-int(l in row)+int(m in row) for v,row in zip(z0,I)]
            lifts=[sum(f[t] for t in row) for row in I]
            assert lifts==[d*v for v in z]
            assert any(x%n for x in lifts)
            assert sum(v*v for v in f)==2+2*k*(n-k)
            assert sum(max(v,0) for v in z)==n+k*(B-2)
            assert tuple(f) not in seen
            seen.add(tuple(f))
    if exhaustive:
        assert len(seen)==(n+1)*n*(n-1)*comb(n,k)**2
    print(f'n={n}, d={d}: {len(seen)} distinct verified words, support {2+2*k*(n-k)}')

def binary_check(n=4):
    I,L=plane(2,n)
    seen=set()
    for p,q in combinations(range(n*n),2):
        pp,qq=set(I[p]),set(I[q])
        pairs=[(l,m) for l,m in zip(I[p],I[q]) if l!=m]
        assert len(pairs)==n
        for mask in range(1,(1<<n)-1):
            f=[0]*len(L)
            for j,(l,m) in enumerate(pairs):
                f[l]=(-1 if mask>>j&1 else 1)
                f[m]=-f[l]
            out=[sum(f[l] for l in row) for row in I]
            assert all(x%2==0 for x in out) and any(x%n for x in out)
            assert tuple(f) not in seen
            assert sum(v*v for v in f)==2*n and len(pp&qq)==1
            seen.add(tuple(f))
    assert len(seen)==comb(n*n,2)*((1<<n)-2)
    print(f'n={n}, d=2, all nontrivial sign flips: {len(seen)} distinct verified words.')

if __name__=='__main__':
    for p,n,d,exhaustive in [(2,4,2,True),(2,8,2,False),(2,8,4,False),
                             (3,9,3,False),(2,16,2,False),(2,16,4,False),
                             (2,16,8,False),(3,27,3,False),(3,27,9,False)]:
        check(p,n,d,exhaustive)
    binary_check()
