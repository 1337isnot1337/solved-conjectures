from delta import *
from collections import Counter
A=Counter()
for n,m,t,H in cases11():
    w=20*t-5*n-4*m
    if w<0:continue
    E=tuple(sum(1<<x for x in e) for e in H)
    D=degree(E)
    if max(D.values())>3:continue
    if not all(covers(tuple(g for g in E if g!=f))[0]==t-1 for f in E):continue
    _,T=covers(E)
    I=[(x,y) for x,y in combinations(D,2) if not any(x&z and y&z for z in T)]
    nc=set(x for x in D if D[x]<=2)
    Jr=[(x,y)for x,y in I if x in nc and y in nc]
    key=(w,n,m,t,tuple(sorted(Counter(D.values()).items())),len(I),len(Jr),twinF(E))
    if not A[key] and w>=1 and I:print(key,' '.join(label(g) for g in E))
    A[key]+=1
    covers.cache_clear()
print(sorted(A.items(),reverse=True)[:24])
