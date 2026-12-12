from check_leaf import *
from check_thirty_three import covers
from collections import Counter
def example(H):
 D=degree(H)
 P=[v for v in D if v>8 and D[v]<3]
 A=set()
 for w in range(1<<len(P)):
    v=sum(p for i,p in enumerate(P) if w>>i&1)
    K=tuple(e for e in H if not v&e)
    t,T=covers(K)
    S=reduce(or_,T)&15
    A.add((w.bit_count(),t,S.bit_count()))
 return tuple(sorted(A))
C=Counter()
for sets in supports():
 for M in product(*(matchings(*s)for s in sets)):
    pairs={e for m in M for e in m}
    if len(pairs)!=8:continue
    counts=Counter(x for e in pairs for x in e)
    choices=[set(options(t,M,pairs,counts))-{None} for t in TRIPLES]
    for caps in product(*choices):
        spokes=[(1<<k)+(1<<a)+(1<<b)for k in COLORS for a,b in M[k]]
        H=tuple(spokes)+tuple(set(caps)-{0})
        if not allowed(H):continue
        if len(degree(H))==10:
            P=[v for v in degree(H)if v>8 and degree(H)[v]<3]
            for x in [0,1,2,4,8]:
                K=tuple(e for e in H if not e&x)
                good=lambda K:tuple(covers(tuple(e for e in K if not e&p))[0]for p in [0,*P,sum(P)])
                if x:
                    for f in K:
                        C[good(tuple(g for g in K if g!=f))]+=1
print(C)
