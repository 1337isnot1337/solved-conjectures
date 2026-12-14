from itertools import combinations
from functools import lru_cache
from random import Random

def e(a,b):return tuple(sorted((a,b)))
def minimum_cover(n,E):
    A=[0]*n
    for a,b in E:A[a]|=1<<b;A[b]|=1<<a
    full=(1<<n)-1
    end=[0]*(full+1)
    for v in range(n):end[1<<v]=1<<v
    for w in range(1,full+1):
        for v in range(n):
            if end[w]>>v&1:
                for z in range(n):
                    if A[v]>>z&1 and not w>>z&1:end[w|1<<z]|=1<<z
    @lru_cache(None)
    def path(w):
        L=[];prev=None
        while w:
            z=next(z for z in range(n) if end[w]>>z&1 and (prev is None or A[prev]>>z&1))
            L.append(z);w^=1<<z;prev=z
        return tuple(L)
    @lru_cache(None)
    def go(w):
        if not w:return ()
        if end[w]:return (path(w),)
        best=None;z=w&-w;u=w
        while u:
            if u&z and end[u]:
                P=(path(u),)+go(w^u)
                if best is None or len(P)<len(best):best=P
            u=(u-1)&w
        return best
    return go(full)

def canonical(C):return tuple(sorted(C,key=lambda W:W[-1]))

def closure(C,i,E):
    A={W[0] for j,W in enumerate(C) if j!=i}
    B={W[-1] for W in C};Z=A|B
    todo=[canonical(C)];known=set(todo)
    R=set();moves=0;cross=0
    while todo:
        F=todo.pop()
        i=next(j for j,W in enumerate(F) if W[0] not in A)
        x=F[i][0];R.add(x)
        assert {W[-1] for W in F}==B
        assert all(a not in A or e(x,a) not in E for a in A)
        for j,Q in enumerate(F):
            for k,z in enumerate(Q[1:-1],1):
                if e(x,z) not in E:continue
                if i==j:
                    G=list(F);G[i]=Q[:k][::-1]+Q[k:]
                else:
                    G=[W for f,W in enumerate(F) if f not in (i,j)]+[Q[:k+1]+F[i],Q[k+1:]]
                    cross+=1
                H=canonical(G)
                allv=[u for W in H for u in W]
                assert len(allv)==len(set(allv)) and len(H)==len(C)
                assert all(e(a,b) in E for W in H for a,b in zip(W,W[1:]))
                if H not in known:known.add(H);todo.append(H)
                moves+=1
    ext=lambda D:{v for ab in D if set(ab)&R for v in ab if v not in R}
    F0={e(a,b) for W in C for a,b in zip(W,W[1:])}
    assert (ext(E)-Z)<=ext(F0)
    return len(known),moves,cross

rg=Random(20261214);st=rot=cross=0
for _ in range(350):
    n=rg.randint(4,9);q=rg.choice([.15,.22,.30,.45,.55])
    E={ab for ab in combinations(range(n),2) if rg.random()<q}
    P=minimum_cover(n,E)
    C=tuple(W if rg.random()<.5 else W[::-1] for W in P)
    for i in range(len(C)):
        a,b,c=closure(C,i,E);st+=a;rot+=b;cross+=c
print(f"Checked {st} reachable labelled covers, {rot} rotations and {cross} actual cross-path pivots.")
