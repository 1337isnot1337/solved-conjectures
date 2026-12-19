#!/usr/bin/env python3
"""Check the structural dichotomy of every nonsingleton sampled fiber."""
from itertools import combinations,product
from collections import defaultdict,Counter
from math import comb
from verify_two_line_modular_words import plane

def check(p,n,w):
    I,L=plane(p,n)
    LS=list(map(set,L))
    options=[tuple(combinations(range(d*n,(d+1)*n),w)) for d in range(n+1)]
    fibers=defaultdict(list)
    for F in product(*options):
        F=frozenset(l for g in F for l in g)
        fibers[tuple(sum(l in F for l in row)%n for row in I)].append(F)
    counts=Counter()
    maximal=Counter()
    maximum=max(map(len,fibers.values()))
    assert maximum==(n*n if w in (1,n-1) else comb(n,w))
    for group in fibers.values():
        if len(group)==1:
            counts['singleton']+=1
            continue
        g0=group[0]
        Z=[]
        for g in group[1:]:
            zz=[sum(int(l in g)-int(l in g0) for l in row) for row in I]
            assert all(v%n==0 for v in zz)
            Z.append(tuple(v//n for v in zz))
        U={i for z in Z for i,v in enumerate(z) if v}
        common=[l for l,row in enumerate(LS) if U<=row]
        if common:
            assert len(common)==1
            l=common[0]
            a,b=(sum(all((j in g0)==s for j in I[x] if j!=l) for x in L[l])
                 for s in (True,False))
            assert len(group)==comb(a+b,a)
            counts['fixed-line']+=1
            if len(group)==maximum:maximal['fixed-line']+=1
        else:
            assert all(sum(v!=0 for v in z)==2 for z in Z)
            gset=set(group)
            ok=0
            for sign in (-1,1):
                cand=set.intersection(*({i for i,v in enumerate(z) if v==sign} for z in Z))
                if not cand:continue
                assert len(cand)==1
                x=cand.pop()
                subsets=gset if sign==-1 else {frozenset(range(len(L)))-g for g in gset}
                g1=g0 if sign==-1 else frozenset(range(len(L)))-g0
                assert set(I[x])<=g1
                h=g1-set(I[x])
                assert subsets=={h|set(row) for row in I if h.isdisjoint(row)}
                k=len(h)//(n+1)
                assert len(group)*(k+1)<=n*(n-k)
                ok+=1
            assert ok==1
            counts['star-type']+=1
            if len(group)==maximum:maximal['star-type']+=1
    if w==2 and n==4:
        hyp=sum(all(sum(l in h for l in row) in (0,2) for row in I)
                for h in map(frozenset,product(*(tuple(range(d*n,(d+1)*n)) for d in range(n+1)))))
        assert hyp==48
        assert maximal=={'fixed-line':n*(n+1)*comb(n,w),'star-type':2*hyp}
    print(f'n={n}, w={w}: {dict(counts)}; maximum={maximum}; maximizing {dict(maximal)}')

if __name__=='__main__':
    check(2,4,1)
    check(2,4,2)
    check(2,4,3)
