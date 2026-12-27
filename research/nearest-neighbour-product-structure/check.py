"""Exact check of the point set and the balls (integers only). Usage: check.py LMAX"""
import sys
from collections import deque
def nodes(j,L):            # level-j nodes: x+y and x-y are 2^j*odd, |x+-y| <= 2^L-2^j ; coordinates doubled
    r=range(-(2**(L-j)-1),2**(L-j),2)
    return [(2**j*(a+b),2**j*(a-b)) for a in r for b in r]     # = 2*(x,y) with x+y=2^j a, x-y=2^j b
def build(L):
    P={}                   # point (2x,2y,2z) -> kind
    N=[set(nodes(j,L)) for j in range(L+1)]
    for p in N[0]: P[(p[0],p[1],2)]=('n',0)
    S=N[0]; mids=set()
    for (x,y) in S:
        for (dx,dy) in ((2,2),(2,-2)):       # neighbours at (x,y)+(1,1),(1,-1), doubled
            if (x+dx,y+dy) in S: mids.add((x+dx//2,y+dy//2))
    for m in mids: P[(m[0],m[1],2)]=('m',0)
    for j in range(1,L+1):
        assert not (N[j]&N[j-1])
        for p in N[j]: P[(p[0],p[1],2**(j+1))]=('n',j)
        for p in N[j-1]: P[(p[0],p[1],2**(j+1))]=('c',j)
    assert len(P)==sum(map(len,N))+sum(map(len,N[:-1]))+len(mids)
    return P,N,mids
def intended(P,N,mids,L):
    E=set()
    for m in mids:
        q=[(m[0]+dx,m[1]+dy,2) for dx in(-1,1) for dy in(-1,1) if P.get((m[0]+dx,m[1]+dy,2))==('n',0)]
        assert len(q)==2
        for a in q: E.add(frozenset((a,(m[0],m[1],2))))
    for j in range(1,L+1):
        for p in N[j-1]:
            c=(p[0],p[1],2**(j+1)); E.add(frozenset((c,(p[0],p[1],2**j))))
            par=[(p[0]+s*2**j,p[1],2**(j+1)) for s in(-1,1)]+[(p[0],p[1]+s*2**j,2**(j+1)) for s in(-1,1)]
            par=[q for q in par if P.get(q)==('n',j)]
            assert len(par)==1; E.add(frozenset((c,par[0])))
    return E
def main(L):
    P,N,mids=build(L); pts=list(P); E=intended(P,N,mids,L)
    d2=lambda a,b:(a[0]-b[0])**2+(a[1]-b[1])**2+(a[2]-b[2])**2
    got=set()
    for a in pts:
        if P[a][0]=='n': continue
        D=sorted((d2(a,b),b) for b in pts if b!=a)
        assert D[1][0]<D[2][0]            # the two nearest are strict
        for _,b in D[:2]: got.add(frozenset((a,b)))
    assert got==E
    adj={a:[] for a in pts}
    for e in E:
        a,b=tuple(e); adj[a].append(b); adj[b].append(a)
    root=(0,0,2**(L+1)); dist={root:0}; Q=deque([root])
    while Q:
        a=Q.popleft()
        for b in adj[a]:
            if b not in dist: dist[b]=dist[a]+1; Q.append(b)
    assert len(dist)==len(pts) and max(dist.values())==2*L+1 and max(map(len,adj.values()))<=5
    # balls: heights scaled by 3/4; node radius 2^j/4, corner (level j) radius 2^j/4, midpoint radius sqrt2/2-1/4
    # work in units 1/8: positions (4X,4Y,3Z) from doubled coordinates; radius 2*2^j ; midpoint radius 4*sqrt2-2
    def touch(a,b):       # sign of dist - (ra+rb); returns -1,0,1 exactly
        D=16*((a[0]-b[0])**2+(a[1]-b[1])**2)+9*(a[2]-b[2])**2
        ra=[2*2**P[a][1],0] if P[a][0]!='m' else [-2,4]; rb=[2*2**P[b][1],0] if P[b][0]!='m' else [-2,4]
        u=ra[0]+rb[0]; v=ra[1]+rb[1]      # sum = u+v sqrt2 > 0 ; square = u^2+2v^2 + 2uv sqrt2
        p=D-u*u-2*v*v; q=-2*u*v           # sign of p+q sqrt2
        if p==0 and q==0: return 0
        if p>=0 and q>=0: return 1
        if p<=0 and q<=0: return -1
        s=p*p-2*q*q
        return (1 if s>0 else -1) if p>0 else (-1 if s>0 else 1)
    T=set()
    for i,a in enumerate(pts):
        for b in pts[:i]:
            s=touch(a,b); assert s>=0
            if s==0: T.add(frozenset((a,b)))
    assert T==E
    print("L",L,"points",len(pts),"edges",len(E),"radius",max(dist.values()),"ok",flush=True)
for L in range(1,int(sys.argv[1])+1): main(L)
