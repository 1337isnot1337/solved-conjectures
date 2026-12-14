from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random

rng=Random(40219)

def closure(pred):
    for j in range(len(pred)):
        for i in range(j):
            if pred[j]>>i&1:
                pred[j]|=pred[i]
    return pred

def cnt(pred):
    full=(1<<len(pred))-1
    @lru_cache(None)
    def f(I,a=-1,b=-1):
        if I==full:return 1
        return sum(f(I|(1<<j),a,b) for j in range(len(pred)) if not (I>>j&1) and
                   not (pred[j]&~I) and (j!=b or I>>a&1))
    return f

def balance(pred):
    F=cnt(pred); n=len(pred); total=F(0)
    return max((min(F(0,i,j),F(0,j,i)) for i,j in combinations(range(n),2)),default=0)/Fraction(total)

seams=weights=half=0
for z in range(120):
    l,r=rng.randrange(2,7),rng.randrange(1,8)
    s=rng.randrange(1,r+1)
    L=closure([sum(1<<i for i in range(j) if rng.randrange(4)==0) for j in range(l)])
    R=closure([(1<<j)-1 if j<s else sum(1<<i for i in range(j) if rng.randrange(4)==0) for j in range(r)])
    P=L+[(R[j]<<l)|((1<<(l-(j<s)))-1) for j in range(r)]
    assert closure(P.copy())==P
    CL,CR,CP=cnt(L),cnt(R),cnt(P)
    a=Fraction(cnt(L[:-1])(0),CL(0))
    qs=[Fraction(CR((1<<j)-1),CR(0)) for j in range(1,s+1)]
    Z=1+a*sum(qs)
    assert CP(0)==CL(0)*CR(0)*Z
    for i in range(s):
        assert Fraction(CP(0,l+i,l-1), CP(0))==a*sum(qs[i:])/Z
        weights+=1
    d=max(balance(L),balance(R))
    assert balance(P)>=d/(1+d)
    if d==Fraction(1,2):
        assert balance(P)>=Fraction(1,3)
        half+=1
    seams+=1
print(f"PASS {seams} chain-star seams; {weights} exact crossing probabilities; {half} half-balanced-side cases")
