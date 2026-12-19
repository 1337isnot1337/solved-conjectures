from fractions import Fraction
from functools import lru_cache
from math import comb
from random import Random
from collections import Counter
from itertools import combinations_with_replacement, combinations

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

ncase=arcs=high=weighted=assoc=tp=0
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
    mass=Counter()
    for path in EP:
        where={x:i for i,x in enumerate(path)}
        f=tuple(sum(where[i]<where[l+j] for i in range(l-p,l)) for j in range(s))
        mass[f]+=1
    legal=[f for f in combinations_with_replacement(range(p+1),s)
           if all(j<seam[i] for j in range(s) for i in range(f[j],p))]
    assert set(legal)==set(mass)
    envelope=Counter()
    for f in legal:
        t=p-f[0];h=sum(x<p for x in f)
        assert mass[f] == sum(n for a,n in tails.items() if a>=t)*sum(n for b,n in heads.items() if b>=h)
        envelope[t,h]+=mass[f]
        weighted+=1
    for i,k in combinations(range(p+1),2):
        for j,m in combinations(range(s+1),2):
            assert envelope[i,j]*envelope[k,m]>=envelope[i,m]*envelope[k,j]
            tp+=1
    ev=[(i,j) for i in range(p) for j in range(s)]
    for (i,j),(k,m) in combinations(ev,2):
        a=sum(w for f,w in mass.items() if f[j]>i)
        b=sum(w for f,w in mass.items() if f[m]>k)
        both=sum(w for f,w in mass.items() if f[j]>i and f[m]>k)
        assert len(EP)*both>=a*b
        assoc+=1
    for i,j in ev:
        a=sum(w for f,w in mass.items() if f[j]>i)
        b=sum(f[j]>i for f in legal)
        assert a*len(legal)>=b*len(EP)
    ncase+=1
print(f"PASS {ncase} exact interface posets; {arcs} crossing probability counts; {high} high-crossing certificates; {weighted} weight identities; {assoc} correlations; {tp} envelope minors")
