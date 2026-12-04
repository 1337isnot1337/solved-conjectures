from itertools import permutations
from fractions import Fraction
from math import gcd, sqrt, prod
from random import Random

def even(p):
    return sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0
a=[p for p in permutations(range(5)) if even(p)]
ix={p:i for i,p in enumerate(a)}
mul=[[ix[tuple(p[j] for j in q)] for q in a] for p in a]
def adjoining(H,g):
    K=set(H); queue=list(H)
    while queue:
        u=queue.pop()
        for v in (*H,g):
            w=mul[u][v]
            if w not in K:
                K.add(w)
                queue.append(w)
    return frozenset(K)
groups=[frozenset((0,))]
seen=set(groups)
for H in groups:
    for x in range(60):
        if x not in H:
            K=adjoining(H,x)
            if K not in seen:
                groups.append(K)
                seen.add(K)
assert len(groups)==59
cosets={}
for H in groups:
    n=60//len(H)
    cosets.setdefault(n,set()).update(frozenset(mul[g][x] for x in H) for g in range(60))
cosets={n:sorted(s,key=lambda x:tuple(sorted(x))) for n,s in cosets.items()}
rng=Random(274)
B=prod((sqrt(p)+1)/(sqrt(p)-1) for p in [2,3,5])
for _ in range(10000):
    H=sorted(rng.sample(sorted(cosets),rng.randrange(1,len(cosets)+1)))
    X=[rng.choice(cosets[h]) for h in H]
    m=Fraction(len(set.union(*(set(C) for C in X))),60)
    e2=sum(Fraction(len(C&D),60) for C in X for D in X)
    L=sum(Fraction(1,h) for h in H)
    upper=sum(Fraction(gcd(h,k),h*k) for h in H for k in H)
    M=max(sum(gcd(h,k)/sqrt(h*k) for k in H) for h in H)
    assert L*L <= m*e2 and e2<=upper
    assert float(upper)<=M*float(L)+1e-12
    assert M<=B+1e-12
print("A5 groups:",len(groups),"distinct cosets:",sum(map(len,cosets.values())))
print("10,000 families: exact intersection and second-moment checks passed; numerical row bounds passed.")
