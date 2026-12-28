"""Exact checks for PROOF.md: sizes and path-partition of the tree, inequality (1),
the telescoping bound, and the final numbers in the disproof."""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run without -O so that the assertions are checked.")

def tree(m):
    b=4**m; edges=[]; layer={}; nid=0; roots=[]
    for i in range(1,m+1):
        l=(b-1)//2**i-1
        s=nid; nid+=1; layer[s]=i; roots.append(s)
        for _ in range(2**i):
            h=nid; nid+=1; layer[h]=i; edges.append((s,h))
            for _ in range(l): layer[nid]=i; edges.append((h,nid)); nid+=1
    edges+=list(zip(roots,roots[1:]))
    return b,nid,edges,layer
for m in range(2,7):
    b,n,E,L=tree(m)
    assert len(E)==n-1 and n<=m*b
    assert all(abs(L[x]-L[y])<=1 for x,y in E)
    cnt={}
    for v in L: cnt[L[v]]=cnt.get(L[v],0)+1
    assert max(cnt.values())<=b
    p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for x,y in E:
        a,c=f(x),f(y); assert a!=c; p[a]=c
    print("m",m,"b",b,"n",n,"ok")
for m in range(2,400):
    b=4**m
    for i in range(1,m+1):
        l=(b-1)//2**i-1
        assert l>=0 and 1+2**i*(1+l)<=b and F(l+1)>=F(b,2**(i+1))
for m in range(2,12):
    for c in (1,2,5):
        D=[F(4**m,6*c*2**i) for i in range(1,m+1)]
        for d in list(range(1,300))+[4**m]:
            assert sum((x/2 for x in D if x<=d),F(0))<=d
for c in range(1,50):
    m=252*c*c+1
    assert F(2*m,504*c*c)>1
print("all checks passed")
