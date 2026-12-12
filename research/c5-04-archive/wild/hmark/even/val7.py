from itertools import combinations
from functools import cache
def test(q):
 U=range(7)
 edges={tuple(k):i for i,k in enumerate(combinations(U,3))}
 neighbors=[0]*35
 for z in range(q):
    X=set(U)-{z}
    for t in combinations(sorted(X),3):
        a=edges[t]
        b=edges[tuple(sorted(X-set(t)))]
        neighbors[a]|=1<<b
 @cache
 def tau(W):
    if W==0:return 0
    r,i=max(((W&neighbors[i]).bit_count(),i) for i in range(35)if W>>i&1)
    if not r:return 0
    return min(1+tau(W^(1<<i)), r+tau(W&~neighbors[i]^(1<<i)))
 m=tau(2**35-1)
 print(q,m,tau.cache_info().currsize)
 return m
assert [test(q)for q in range(8)]==[0,10,10,13,13,15,15,20]

