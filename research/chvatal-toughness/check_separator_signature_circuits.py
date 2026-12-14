from itertools import combinations_with_replacement,permutations,product
from random import Random
r=Random(390)
def exact(c,opts):
    m=len(c); target=[2*x for x in c]
    for E in product(*opts):
        deg=[0]*m;D=[set() for _ in c]
        for a,b in E:deg[a]+=1;deg[b]+=1;D[a].add(b);D[b].add(a)
        if deg!=target:continue
        seen={0};todo=[0]
        while todo:
            v=todo.pop();z=D[v]-seen;seen|=z;todo+=list(z)
        if len(seen)==m:return True
    return False

def brute(c,opts):
    S=tuple(a for a,n in enumerate(c) for _ in range(n))
    def test(L):
        J=[tuple(sorted((a,b))) for a,b in zip(L,L[1:]+L[:1])]
        M={}
        def aug(i,seen):
            for j,v in enumerate(J):
                if j in seen or v not in opts[i]:continue
                seen.add(j)
                if j not in M or aug(M[j],seen):M[j]=i;return True
            return False
        return all(aug(i,set()) for i in range(len(opts)))
    return any(test((S[0],)+L) for L in set(permutations(S[1:])))

for j in range(430):
    n=r.randrange(3,7);m=r.randrange(1,min(4,n+1));c=[1]*m
    for _ in range(n-m):c[r.randrange(m)]+=1
    pairs=list(combinations_with_replacement(range(m),2))
    opt=[set(r.sample(pairs,r.randrange(1,min(4,len(pairs)+1)))) for _ in range(n)]
    assert exact(c,opt)==brute(c,opt)
assert not exact([2,3],[{(0,1)}]*3+[{(1,1)},{(0,0),(1,1)}])
print('430 exact signature-ILP versus cyclic-order decisions and one fractional obstruction')
