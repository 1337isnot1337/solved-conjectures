from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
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

seams=weights=half=gold=0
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
    rho=Fraction(CP(0,l,l-1),CP(0))
    if rho>Fraction(1,2):
        p=[Fraction(CP(0,l+j,l-1),CP(0)) for j in range(s)]
        cuts=[j for j in range(s-1) if p[j]>=Fraction(1,2)>=p[j+1]]
        assert cuts and any(p[j]-p[j+1]<=max(1-p[j],p[j+1])<=Fraction(1,2) for j in cuts)
        gold+=1
    elif rho==Fraction(1,2):
        gold+=1
    elif d==Fraction(1,2):
        side=L if balance(L)==Fraction(1,2) else R
        F=cnt(side)
        n0=len(side)
        a0,b0=next((i,j) for i,j in combinations(range(n0),2) if 2*F(0,i,j)==F(0))
        if side is R: a0+=l;b0+=l
        # Count the four branches of the two chosen comparisons directly.
        def joint(I,xc,ac):
            if I==(1<<(l+r))-1:return 1
            key=I,xc,ac
            if key in mem:return mem[key]
            v=0
            for j in range(l+r):
                if I>>j&1 or P[j]&~I:continue
                yy=int(j==l-1 and I>>l&1) | xc
                aa=int(j==b0 and I>>a0&1) | ac
                if j==l-1 and bool(yy)!=bool(cross):continue
                if j==b0 and bool(aa)!=bool(fair):continue
                v+=joint(I|1<<j,yy,aa)
            mem[key]=v
            return v
        cells={}
        for cross,fair in product((0,1),repeat=2):
            mem={}
            cells[cross,fair]=joint(0,0,0)
        assert sum(cells.values())==CP(0)
        v=[[cells[cross,fair] if rho>=Fraction(1,3) else cells[fair,cross] for fair in (0,1)] for cross in (0,1)]
        assert all(sum(z)+max(z)<=CP(0) for z in v)
        gold+=1
    seams+=1
print(f"PASS {seams} chain-star seams; {weights} exact crossing probabilities; {half} half-balanced-side cases; {gold} golden partition certificates")
