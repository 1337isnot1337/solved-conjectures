from itertools import combinations
from random import Random
def c(G,V):
    V=set(V);ans=0
    while V:
        todo=[V.pop()];ans+=1
        while todo:
            Z=G[todo.pop()]&V
            V-=Z;todo+=list(Z)
    return ans
def subsets(n):
    return [set(i for i in range(n) if m>>i&1) for m in range(1<<n)]
r=Random(390)
for trial in range(320):
    n=r.randrange(1,5);q=r.randrange(1,5);t=r.randrange(1,4)
    H=[set() for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j==i+1 or r.random()<.4:H[i].add(j);H[j].add(i)
    J=[s.copy() for s in H]+[set(range(n,n+q))-{i} for i in range(n,n+q)]
    for i in range(n):
        for j in range(n,n+q):
            if r.random()<.5:J[i].add(j);J[j].add(i)
    d=max([0]+[t*c(H,A)-(n-len(A)) for A in subsets(n) if c(H,A)>=2])
    pred=q>=d
    for A in subsets(n)[1:]:
        B=set().union(*(J[i] for i in A))-A
        pred &= len(B-set(range(n)))>=min(q,t+t*c(H,A)-len(B&set(range(n))))
    actual=all(c(J,A)<=1 or n+q-len(A)>=t*c(J,A) for A in subsets(n+q))
    assert bool(pred)==actual
print('320 exact actual-port cut equivalences')
