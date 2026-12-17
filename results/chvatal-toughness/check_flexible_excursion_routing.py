from random import Random
from math import log
from collections import Counter

count=0
for d in range(4,16):
    for m in range(1,51):
        K=0
        while (d-1)**K<2*m:K+=1
        a=100*(d+1)*m
        total=0
        for r in range(2,a//16+1):
            j=1
            while (r//2)*(d-1)**j<2*m:j+=1
            assert 1<=j<=K
            total+=2*j
            assert total<=2*r+12*m/log(d-1)
            assert total<a/4
            count+=1
rng=Random(20261214)
assembly=singletons=0
for _ in range(500):
    n=rng.randint(4,30);p=rng.randint(1,6)
    V=list(range(n)); lab=[None]*n
    for i,j in enumerate(rng.sample(range(n),min(p,n))):lab[j]=i
    for j in range(n):
        if lab[j] is None and rng.random()<.8:lab[j]=rng.randrange(p)
    E=[(u,V[(j+1)%n],lab[j]) for j,u in enumerate(V)]
    fresh=n
    for i in range(p):
        cuts=[j for j,e in enumerate(E) if e[2]==i]
        if not cuts:continue
        chunks=[]
        for j,k in zip(cuts,cuts[1:]+[cuts[0]+len(E)]):
            chunks.append(E[j+1:k] if k<len(E) else (E[j+1:]+E[:k-len(E)]))
        starts=[E[j][1] for j in cuts]
        ends=[E[k%len(E)][0] for k in cuts[1:]+[cuts[0]+len(E)]]
        for q,A in enumerate(chunks):
            if A:assert (A[0][0],A[-1][1])==(starts[q],ends[q])
            else:
                assert starts[q]==ends[q]
                singletons+=1
        active=[v for a,b in zip(starts,ends) for v in set((a,b))]
        assert len(active)==len(set(active))>=2
        order=rng.sample(range(len(chunks)),len(chunks))
        P=[]
        for q in order:
            A=chunks[q]
            if rng.random()<.5:
                A=[(v,u,l) for u,v,l in reversed(A)]
                starts[q],ends[q]=ends[q],starts[q]
            P.append(A)
        Y=[]
        for j,q in enumerate(order):
            Y+=P[j]
            Y.extend(((ends[q],fresh,None),(fresh,starts[order[(j+1)%len(order)]],None)))
            fresh+=1
        canon=lambda U:Counter((min(a,b),max(a,b),z) for a,b,z in U)
        assert all(a[1]==b[0] for a,b in zip(Y,Y[1:]+Y[:1]))
        assert len(Y)==len({a for a,_,_ in Y})
        C=canon(Y); D=canon([e for e in E if e[2]!=i])
        assert all(C[k]>=D[k] for k in D)
        E=Y;assembly+=1
print(f"Checked {count} budget prefixes and {assembly} sequential reorderings with {singletons} singleton objects.")
