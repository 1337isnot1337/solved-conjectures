from wprobe import *
from collections import Counter
C=Counter()
for n,m,t,H in cases11():
 w=42*t-11*n-8*m;D=n-m
 if w<1:continue
 E=tuple(sum(1<<i for i in e)for e in H)
 d=degree(E)
 L=[x for x in d if d[x]==1]
 Y=[(x,y)for x,y in combinations(d,2) if incompatible(E,x,y)]
 C[w,D,n,min(d.values()),max(d.values()),twinF(E),len(Y)]+=1
 if w>=2 and (not twinF(E) or w>=3):
    print((w,D,n,min(d.values()),max(d.values()),twinF(E),len(Y)),s0(E))
    if L and n==10:print(' '.join('.'.join(map(str,sorted(e))) for e in H))
 covers.cache_clear()
print(sorted(C.items()))
