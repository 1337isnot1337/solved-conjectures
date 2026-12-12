from clawsmall import *
def go(K):
    s=sum(1<<i for i in range(8,11))
    H=K+(s,)
    D=degree(H)
    C=sum(boundary(H))
    W=sum(x for x in D if D[x]==1)
    if not all(any(c&x for c in covers(K)[1]) for x in degree(K)):return
    v=1<<11
    G=sorted(hard_groups(H),key=lambda g:g[0])
    def ex(i,L,g,need,twice):
        for a,b,c in G:
            if a<=g or (a|b|c)&~need:continue
            n=(a|b|c)
            p=1<<(12+i)
            z=L+(a|v|p,b|p,c|p)
            if i==2:
                if allowed(z):yield z
            elif i==0 or ((need^n)|twice).bit_count()==5:
                yield from ex(i+1,z,a,need^n|twice,twice&~n)
    yield from ex(0,H,0,C,W)
def key(K):
    # sorted degree, rank by all minimum covers incl
    best=None
    from itertools import permutations
    for P in permutations(K):
        k=tuple(sorted(sum(1<<i for i,e in enumerate(P) if e&v) for v in degree(P)))
        if best is None or k<best:best=k
    return best
def easy(H):
    # 3 in core, TauK=3
    for T in covers(H[:5])[1]:
        z=[e for e in H[6:] if not e&T]
        for a in (1<<8,1<<9,1<<10):
            r=[e for e in z if not e&a]
            for x in (1<<12,1<<13,1<<14,1<<11):
                if reduce(int.__and__,(e for e in r if not e&x),32767):return True
    return False
A={key(K):K for K in ks()}
print(len(A),flush=True)
C=Counter()
for K in A.values():
    for H in go(K):
        if not easy(H):
            t=covers(H)[0];C[t]+=1
            assert t<=6,H
            covers.cache_clear()
        else:C['easy']+=1
    print(K,C,flush=True)
