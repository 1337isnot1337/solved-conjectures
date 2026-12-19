from functools import lru_cache
from fractions import Fraction
from itertools import product

def count(base,req=()):
    P=base.copy()
    for a,b in req:P[b]|=1<<a
    n=len(P); full=(1<<n)-1
    @lru_cache(None)
    def f(I):
        if I==full:return 1
        return sum(f(I|1<<i) for i in range(n) if not (I>>i&1 or P[i]&~I))
    return f(0)

for m in (1,3,5,9,15):
    ll=4*m+1
    a1,a2=3*m-1,4*m
    b1,b2=ll,ll+1
    x,z=(3*m-1)//2,3*m+(m-1)//2
    L=[(1<<j)-1 if j<3*m else ((1<<j)-(1<<(3*m))) if j<4*m else (1<<(4*m))-1 for j in range(ll)]
    R=[0,1,3,1,0]
    P=L+[(R[j]<<ll) | sum(1<<i for i in range(ll) if (i,ll+j) not in {(a1,b1),(a2,b1),(a2,b2)}) for j in range(5)]
    total=count(P)
    actual=[Fraction(count(P,((v,u),)),total) for u,v in [(a1,b1),(a2,b1),(a2,b2)]]
    assert actual==[Fraction(9,31),Fraction(21,31),Fraction(7,31)]
    assert Fraction(count(L,((x,z),)),count(L))==Fraction(1,2)
    for small in ((x,z),(z,x)):
        mass=count(P,(small,))
        assert max(mass+count(P,(small,last)) for last in ((a1,b1),(b1,a1)))<=total
print("PASS all three exact crossing fractions and both adaptive golden branches at five odd sizes")
