from fractions import Fraction
from functools import lru_cache
from math import comb
from random import Random
from collections import Counter

rng=Random(4317)
def closure(P):
    for j in range(len(P)):
        for i in range(j):
            if P[j]>>i&1:P[j]|=P[i]
    return P
def ex(P):
    def go(I,order):
        if len(order)==len(P):
            yield tuple(order);return
        for j,p in enumerate(P):
            if not (I>>j&1 or p&~I):
                yield from go(I|1<<j,order+[j])
    return list(go(0,[]))

ncase=arcs=high=mono=fair=gold=0
for _ in range(90):
    l,r=rng.randrange(2,6),rng.randrange(2,7)
    p,s=rng.randrange(1,l+1),rng.randrange(1,r+1)
    seam=sorted([rng.randrange(1,s+1) for i in range(p-1)]+[s])
    L=closure([sum(1<<i for i in range(j) if (j>=l-p or rng.randrange(4)==0)) for j in range(l)])
    R=closure([sum(1<<i for i in range(j) if (j<s or rng.randrange(4)==0)) for j in range(r)])
    P=L+[(R[j]<<l)|sum(1<<i for i in range(l) if i<l-p or j>=seam[i-(l-p)]) for j in range(r)]
    assert closure(P.copy())==P
    EL,ER,EP=ex(L),ex(R),ex(P)
    tails=Counter()
    for path in EL:
        a=0
        for i in reversed(path):
            if i<l-p:break
            a+=1
        tails[a]+=1
    heads=Counter()
    for path in ER:
        b=0
        for j in path:
            if j>=s:break
            b+=1
        heads[b]+=1
    total=0
    nums=[0]*s
    for a,ca in tails.items():
        for b,cb in heads.items():
            @lru_cache(None)
            def G(i,j,z):
                if i==a and j==b:return 1
                result=0
                if i<a and not (z>=0 and i==a-1 and j<=z):result+=G(i+1,j,z)
                if j<b and all(j<seam[h] for h in range(p-a+i,p)):
                    result+=G(i,j+1,z)
                return result
            total+=ca*cb*G(0,0,-1)
            if a:
                for z in range(b):nums[z]+=ca*cb*G(0,0,z)
    assert total==len(EP)
    for j,k in enumerate(nums):
        assert k==sum(path.index(j+l)<path.index(l-1) for path in EP)
        arcs+=1
    M=comb(p+s-1,p-1)
    rho=Fraction(nums[0],total)
    if rho >= 1-Fraction(1,3*M):
        v=[Fraction(x,total) for x in nums]+[Fraction(0)]
        assert any(v[i]>=Fraction(1,2)>=v[i+1] and v[i]-v[i+1]<=max(1-v[i],v[i+1])<=Fraction(1,2) for i in range(s-1))
        high+=1
    Q=[sum(sum(path.index(i)<path.index(l) for i in range(l-p,l))==j for path in EP) for j in range(p+1)]
    assert all(Q[i]>=Q[i+1] for i in range(p-1))
    mono+=max(p-1,0)
    U=[sum(path.index(l)<path.index(i) for path in EP) for i in range(l-p,l)]
    first=[sum(path.index(l+j)<path.index(l-p) for path in EP) for j in range(s)]
    if 3*U[-1]>=total:
        assert any(total<=3*v<=2*total for v in U+first)
        fair+=1
    if 2*U[-1]>=total:
        equal=any(2*v==total for v in U+first)
        row=any(2*first[j]>=total>=2*first[j+1] and first[j]-first[j+1]<=max(total-first[j],first[j+1]) for j in range(s-1))
        col=any(2*U[i]<=total<=2*U[i+1] and U[i+1]-U[i]<=max(U[i],total-U[i+1]) for i in range(p-1))
        assert equal or row or col
        gold+=1
    ncase+=1
print(f"PASS {ncase} exact interface posets; {arcs} crossing probability counts; {mono} initial-run inequalities; {fair} balanced cross cases; {gold} golden cases")
