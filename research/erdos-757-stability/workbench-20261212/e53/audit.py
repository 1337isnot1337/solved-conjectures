"""Local author diagnostics for the 53-coefficient bound. No dependence in proof."""
from itertools import combinations,product
from fractions import Fraction as R
from collections import Counter
from functools import cache
def W(n,m,t):return 53*t-13*n-11*m
def V(n,m,t):return 42*t-10*n-9*m
def p(n,m,t):return 3*n+2*m-11*t
def h(n,m,t):return 8*n+7*m+4-33*t
for a in product(range(4),repeat=3):
    assert W(*a)==V(*a)-p(*a)
    assert h(*a)==3*p(*a)-a[0]+a[1]+4
assert W(1,4,1)==-4 and W(2,2,1)==5 and W(7,6,3)==2 and W(3,1,1)==3
assert V(10,8,4)==-4 and W(1,2,0)==-35
assert R(29,53)-R(95,174)==R(11,9222)
assert R(5,9)-R(29,53)==R(4,477)
assert [(n,m,t,W(n,m,t)) for m in range(1,8) for t in range(1,m+1) for n in range(m+2,2*m+2) if W(n,m,t) in (5,7)]==[(10,7,4,5)]
assert V(28,24,12)==8 and p(28,24,12)==0
for E in range(1,110):
    if E>=2:assert 2+11*E-40+26>7*(E-1)
    if E>=3:
        assert 5+11*E-27>5*(E-1)
        assert 2+11*E-27+13>5*(E-1)
        assert -15+11*E>5*E
        assert 9*E-24+10>5*(E-1)
    if E>=4:
        assert 2+11*E-27>5*(E-1)
        assert 8+11*E-40+13>7*(E-1)
        assert 9*E-19>5*(E-1)
    if E>=5:
        assert 8+11*E-40>5*(E-1)
        assert 9*E-24>5*(E-1)
for s,E,i,j in product(range(-20,5),range(1,35),range(10),range(10)):
    W2=9*E-10-s+10*i+4*j
    if W2>5*E:continue
    assert E<=3
    if i:assert (s,E,i,j)==(4,1,1,0)
    if E==3:assert j==0
    if E==2 and j:assert 8<=W2<=10
print("Numerical identities and slack comparisons passed")
def bits(x):
    while x:
        a=x&-x
        yield a
        x-=a
def cubic(blocks):
    n=sum(blocks)
    L=set()
    v=0
    for b in blocks:
        if b>=3:
            for j in range(b): L.add((1<<(v+j))|(1<<(v+(j+1)%b)))
        elif b==2:L.add(3<<v)
        v+=b
    free={(1<<i)|(1<<j) for i,j in combinations(range(n),2)}-L
    def generate(P,E):
        if not P:yield tuple(E);return
        a=min(P)
        x,y=bits(a)
        for z in bits(((1<<n)-1)^a):
            if (x|z) in P and (y|z) in P:
                yield from generate(P-{a,x|z,y|z},E+[a|z])
    yield from generate(free,[])
def tests(E):
    m=len(E)
    X=(1<<m)-1
    A=tuple(1<<i for i in range(m))
    Vt=[0]*(X+1)
    masks={v:sum(i for i,e in zip(A,E) if e&v) for v in A}
    tr=[0]*(X+1)
    fs=set()
    for v,S in masks.items():
        assert S.bit_count()==3
        q=sum((e^v) for e in E if e&v)
        for (a,g),(b,h0) in combinations(zip(A,E),2):
            if not g&h0 and (g|h0)==q:fs.add(S|a|b)
    @cache
    def flag(Y):
        f=next((f for f in fs if f&Y==f),0)
        return (1+min(flag(Y^b) for b in bits(f))) if f else 0
    for Y in range(1,X+1):
        i=Y&-Y
        edge=E[i.bit_length()-1]
        Vt[Y]=Vt[Y^i]|edge
        tr[Y]=1+min(tr[Y&~masks[x]] for x in bits(edge))
        if any(tr[Y]==tr[Y^b] for b in bits(Y)):continue
        C=i
        while True:
            T=0
            for v in bits(Vt[C]):T|=masks[v]&Y
            if C==T:break
            C=T
        if C!=Y:continue
        n=Vt[Y].bit_count()
        r=Y.bit_count()
        f=flag(Y)
        if Y==X and not f:f=1
        Z=V(n,r,tr[Y])-4*f
        if Y==X:
            assert Z<=8
            if Z==8:
                assert m==8 and tr[Y]==4 and f==2
                for a,b in combinations(A,2):
                    if flag(Y^a^b)>0:continue
                    u,w=[E[k.bit_length()-1] for k in [a,b]]
                    assert not u&w
                    c,d=bits(X^u^w)
                    assert masks[c]|masks[d]==(Y^a^b)
                    counts['saturating 8-point markings']+=1
        else:
            assert Z<=7
            if Z>=3 and f:
                assert all((Y&masks[v]).bit_count()>=2 for v in bits(Vt[Y]))
        counts['connected critical subfamilies']+=1
    counts['full systems',m,tr[X],flag(X)]+=1
counts=Counter()
for profile in [(1,)*7,(2,)*4,(3,3,3),(3,6),(4,5),(9,)]:
    for E in cubic(profile):tests(E)
print(counts)

