from fractions import Fraction
from functools import lru_cache
from math import comb
from random import Random
from collections import Counter
from itertools import combinations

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

ncase=arcs=high=steps=sweeps=fair_cases=0
for _ in range(90):
    l,r=rng.randrange(2,6),rng.randrange(2,7)
    p,s=rng.randrange(1,l+1),rng.randrange(1,r+1)
    seam=sorted([rng.randrange(1,s+1) for i in range(p-1)]+[s])
    L=closure([sum(1<<i for i in range(j) if (i>=l-p or rng.randrange(4)==0)) for j in range(l)])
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
    rr=[sum(path.index(l+j)<path.index(l-p) for path in EP) for j in range(s)]+[0]
    assert rr[-2]*2<=total
    for j in range(s):
        assert rr[j]-rr[j+1]<=total-rr[j]
        steps+=1
    if 2*rr[0]>total:
        assert any(2*rr[j]>=total>=2*rr[j+1] and rr[j]-rr[j+1]<=max(total-rr[j],rr[j+1]) for j in range(s-1))
        sweeps+=1
    elif 2*rr[0]<total:
        for x,y in combinations(range(l),2):
            if not all(2*sum(path.index(x)<path.index(y) for path in EL if path[-t:]==tuple(range(l-t,l)))==
                       sum(path[-t:]==tuple(range(l-t,l)) for path in EL) if t else
                       2*sum(path.index(x)<path.index(y) for path in EL)==len(EL) for t in range(p)):
                continue
            assert 2*sum(path.index(x)<path.index(y) and path.index(l)>path.index(l-p) for path in EP)==total-rr[0]
            fair_cases+=1
    ncase+=1
print(f"PASS {ncase} exact interface posets; {arcs} crossing probability counts; {high} high-crossing certificates; {steps} first-row bounds; {sweeps} sweeps; {fair_cases} proper-fair checks")
