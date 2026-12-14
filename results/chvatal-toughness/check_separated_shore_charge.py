from itertools import combinations, permutations, product
from fractions import Fraction
from math import ceil
from random import Random

def e(a,b):return tuple(sorted((a,b)))
def sub(V):
    V=tuple(V)
    for k in range(len(V)+1):
        for X in combinations(V,k):yield set(X)
def components(V,E):
    V=set(V);k=0
    while V:
        Q={V.pop()};k+=1
        while Q:
            P=V&({u for u,v in E if v in Q}|{v for u,v in E if u in Q})
            V-=P;Q=P
    return k
def pc(n,E):
    best=n
    for P in permutations(range(n)):
        best=min(best,1+sum(e(a,b) not in E for a,b in zip(P,P[1:])))
    return best
def ham(n,E):
    for P in permutations(range(1,n)):
        C=(0,)+P+(0,)
        if all(e(a,b) in E for a,b in zip(C,C[1:])):return True
    return False

rng=Random(20261214)
joins=arithmetic=tours=isolates=0
for _ in range(420):
    n=rng.randint(1,4);m=rng.randint(1,4)
    if n+m<3:continue
    F={ab for ab in combinations(range(n),2) if rng.random()<.5}
    H={ab for ab in combinations(range(m),2) if rng.random()<.5}
    J=F|{(a+n,b+n) for a,b in H}|{(a,b+n) for a in range(n) for b in range(m)}
    assert ham(n+m,J)==(pc(n,F)<=m and pc(m,H)<=n)
    joins+=1
for b in range(1,8):
    for q in range(2,10):
        for _ in range(500):
            D=[Fraction(rng.randint(-b,2*b),b) for j in range(q)]
            if sum(D)>=1 and all(sum(D)-d<1 for d in D) and all(d<1 for d in D):
                assert all(0<d<1 for d in D) and q<=b
                if q==b:assert all(d==Fraction(1,b) for d in D)
                arithmetic+=1

for k in range(1,9):
    n=(2*k+1)*(8*k+3)+5
    V=set(range(n))
    def adj(a,b):
        return a!=b and min((a-b)%n,(b-a)%n)<=k
    for _ in range(60):
        size=rng.choice((rng.randint(1,8*k+3),rng.randint(8*k+4,n)))
        A=sorted(rng.sample(range(n),size))
        if size<=8*k+3:
            t=max(range(size),key=lambda j:(A[j]-A[j-1])%n)
            b=(A[t]-k)%n
            assert b not in A and {v for v in A if adj(v,b)}=={A[t]}
            isolates+=1
        else:
            z=A[size//2-1]+1
            P={v for v in A if k<=v<z-k}
            Q={v for v in A if v>=z}
            assert min(len(P),len(Q))>=size//4
            assert all(not adj(a,b) for a,b in product(P,Q))
            tours+=1
print(f"Checked {joins} literal join Hamilton decisions, {arithmetic} extremal rational patterns, "
      f"{isolates} degree-one boundary witnesses and {tours} anticomplete internal splits.")
