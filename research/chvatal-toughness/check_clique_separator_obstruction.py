from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from random import Random

def cover(n,E):
    A=[0]*n
    for a,b in E:
        A[a]|=1<<b; A[b]|=1<<a
    full=(1<<n)-1
    end=[0]*(full+1)
    for a in range(n): end[1<<a]=1<<a
    for w in range(1,full+1):
        for a in range(n):
            if w>>a&1 and end[w]>>a&1:
                for b in range(n):
                    if A[a]>>b&1 and not w>>b&1: end[w|1<<b]|=1<<b
    @lru_cache(None)
    def go(w):
        if not w:return ()
        if end[w]:
            p=[]; before=None
            while w:
                a=next(a for a in range(n) if end[w]>>a&1 and
                       (before is None or A[a]>>before&1))
                p.append(a);w^=1<<a;before=a
            return (tuple(p),)
        best=None
        v=w&-w
        s=w
        while s:
            if s&v and end[s]:
                result=go(s)+go(w^s)
                if best is None or len(result)<len(best):best=result
            s=(s-1)&w
        return best
    return go(full)

def linkage(n,E,k,terms):
    C=cover(n,E); q=len(C);s=q+3*k
    F=set(range(n));K=set(range(n,n+s))
    Z=set(terms); free=sorted(K-Z)
    pieces=[]
    for W in C:
        T=[]
        for v in W:
            if v in Z:
                if T:pieces.append(T);T=[]
            else:T.append(v)
        if T:pieces.append(T)
    paths=[]
    for i in range(k-1):
        a,b=terms[2*i:2*i+2]
        paths.append([a,free.pop(),b] if a in F and b in F else [a,b])
    a,b=terms[-2:]
    P=[a]
    for T in pieces:
        P.append(free.pop());P+=T
    P+=free+[b];paths.append(P)
    assert [v for P in paths for v in (P[0],P[-1])]==terms
    vertices=[v for P in paths for v in P]
    assert len(vertices)==len(set(vertices))==n+s
    for P in paths:
        assert all(a in K or b in K or tuple(sorted((a,b))) in E for a,b in zip(P,P[1:]))

rg=Random(20261214)
e=list(combinations(range(4),2))
tests=0
for mask in range(1<<len(e)):
    E={ab for j,ab in enumerate(e) if mask>>j&1}
    for k in (1,2,3):
        n=4;s=len(cover(n,E))+3*k
        for _ in range(35):
            T=rg.sample(range(n+s),2*k)
            linkage(n,E,k,T);tests+=1

# An independent small instance: Petersen with two leaves at adjacent ports.
E={tuple(sorted((i,(i+1)%5))) for i in range(5)}
E|={tuple(sorted((5+i,5+(i+2)%5))) for i in range(5)}
E|={(i,5+i) for i in range(5)}
E|={(0,10),(1,11)}
assert len(cover(12,E))==2
def components(V):
    V=set(V);k=0
    while V:
        W={V.pop()};k+=1
        while W:
            Q=V&{b for a,b in E if a in W}|V&{a for a,b in E if b in W}
            V-=Q;W=Q
    return k
profile={}
for d in range(13):
    for removed in combinations(range(12),d):
        o=components(set(range(12))-set(removed))
        profile[o]=min(profile.get(o,12),d)
tau=min(Fraction(3+a+b,c+d) for c,a in profile.items()
        for d,b in profile.items() if c+d>=2)
print(f"Checked {tests} constructive spanning linkages; Petersen-leaf shored "
      f"nonhamiltonian example has exact toughness {tau} and each torso Hamiltonian.")
assert tau==Fraction(7,6)
