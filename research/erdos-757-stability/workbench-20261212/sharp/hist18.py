from check_thirty_three import *
from pot import *
C=Counter()
for n,m,t,H in cases11():
    z=5*n+3*m+2-18*t
    if z>4 or twin(H):continue
    E=tuple(sum(1<<i for i in e) for e in H)
    T=covers(E)[1]
    d=degree(E)
    Z=sum(not any(c&p and c&q for c in T) for p,q in combinations(d,2))
    F=sum(not any(c&p for c in T) for p in d)
    C[z,n,m,t,min(d.values()),max(d.values()),Z,F]+=1
    covers.cache_clear()
print(C)
