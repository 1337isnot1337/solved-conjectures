"""Exact checks of direction fibers, compression, and palette collision counts."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def dirs(S):
    return {tuple(sorted((x^y,x^z,y^z))) for x,y,z in combinations(S,3)}


def subtables(m,d):
    U = {frozenset([0])}
    for _ in range(d):
        U = {W|{a^x for a in W} for W in U for x in range(1<<m) if x not in W}
    return sorted(U,key=lambda W: sorted(W))


def check_fibers():
    checked=0
    for n in range(3,17):
        for Z in combinations(range(1,16),n-1):
            S=(0,)+Z
            A=set(S)
            D=dirs(S)
            E={x^y for x,y in combinations(S,2)}
            counts=Counter(x for line in D for x in line)
            for d in E:
                U={min(a,a^d) for a in S}
                I={min(a,a^d) for a in S if (a^d) in A}
                Q={min(a^b,a^b^d) for a in I for b in U}
                assert counts[d]==len(Q)-1
            assert 3*len(D)>=(n-1)*len(E)-comb(n,2)
            checked+=1
    print(checked,"complete fiber and incidence checks")


def check_compression():
    X={2,5,7,8,11,15,21,22,23,25,30,31}
    Y={x if x<16 or (x^16) in X else x^16 for x in X}
    D,E=dirs(sorted(X)),dirs(sorted(Y))
    assert len(D)==135 and len(E)==137
    assert len(X)==len(Y)==12
    print("compression 135 -> 137; removed",len(D-E),"added",len(E-D))


def check_palettes():
    m,d=5,3
    q=1<<m
    def mul(a,b):
        out=0
        while b:
            if b&1:out^=a
            a<<=1
            if a&q:a^=0x25
            b>>=1
        return out

    labels={}
    Ds=dirs(range(q))
    for D in Ds:
        orbit={tuple(sorted(mul(t,a) for a in D)) for t in range(1,q)}
        assert orbit<=Ds and len(orbit)<=q-1
        labels[D]=min(orbit)
    U=subtables(m,d)
    families=[{labels[D] for D in dirs(W)} for W in U]
    M=len(families)
    cnt=Counter(labels.values())
    rho=Fraction(sum(x*x for x in cnt.values()),len(Ds)**2)
    assert rho<=Fraction(6,q-2)
    overlap=sum(bool(A&B) for A in families for B in families)
    assert Fraction(overlap,M*M)<=rho*((1<<d)-1)**2*((1<<d)-2)**2/36
    print(M,"subspaces;",len(cnt),"scalar-orbit labels, collision bound checked")


if __name__=="__main__":
    check_fibers()
    check_compression()
    check_palettes()
