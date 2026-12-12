from itertools import combinations
from functools import reduce
from operator import xor

def add(xs):
    return reduce(xor,xs,0)
def pf(a,i):
    if not i:return 1
    u=i[0]
    return add(a[u][v]*pf(a,tuple(j for j in i if j!=u and j!=v)) for v in i[1:])
def check(n,pol):
    q=1<<n
    def prod(x,y):
        v=0
        while y:
            if y&1:v^=x
            x<<=1
            if x>=q:x^=pol
            y>>=1
        return v
    def b(x,y):
        return prod(prod(x,y),x^y)
    def dot(x,y):return (x&y).bit_count()%2
    def wedge(x,y):
        return sum((dot(x,1<<i)*dot(y,1<<j)^dot(x,1<<j)*dot(y,1<<i))<<r for r,(i,j) in enumerate(pairs))
    I=tuple(range(n));pairs=list(combinations(I,2))
    mats={};rad={};co={};planes={j:[] for j in range(1,q)}
    for x,y in combinations(range(1,q),2):
        if x^y>y:planes[b(x,y)].append(wedge(x,y))
    for h in range(1,q):
        mat=[[dot(h,b(1<<i,1<<j)) for j in I] for i in I]
        mats[h]=sum(mat[i][j]<<r for r,(i,j) in enumerate(pairs))
        co[h]=sum(pf(mat,tuple(k for k in I if k not in (i,j)))<<r for r,(i,j) in enumerate(pairs))
        R=[x for x in range(1,q) if all(not dot(h,b(x,1<<i)) for i in I)]
        assert len(R) in (0,3)
        if R:
            rad[h]=wedge(*R[:2]);assert co[h]==rad[h]
    tight=0
    for t,P in planes.items():
        H={i for i in mats if not dot(i,t)}
        W={i for i in rad if i in H}|{0}
        assert add(P)==add(rad[w] for w in W if w)
        assert add(P) and all(dot(add(P),mats[j])==dot(j,t) for j in mats)
        if len(P)!=(1<<(n//2-1))-1:continue
        assert len(W)==len(P)+1 and all(x^y in W for x in W for y in W)
        for a in H-W:
            assert add(co[a^w] for w in W)==add(P)
        for u in H-W:
            for v in H-W:
                if u^v in W:continue
                if n==4:
                    for w in W-{0}:assert add(co[i^w] for i in (u,v,u^v))==rad[w]
        tight+=1
    print(n,len(planes),min(map(len,planes.values())),tight)
for n,pol in [(4,19),(6,67),(8,285)]:check(n,pol)
