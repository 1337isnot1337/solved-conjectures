"""Check physical equal-span exchange and the shortcut core it exposes."""
from collections import defaultdict
from itertools import pairwise, product


def edge(x,y):
    return frozenset((x,y))


def es(p):
    return {edge(x,y) for x,y in pairwise(p)}


def label(c,p,w):
    if p==0: return ("L",c[0])
    if p==w: return ("R",c[1])
    return (*c,p)


def col(u):
    if len(u)==2: return int(u[0]=="R")
    return u[-1]%2


def halves(edges,V):
    assert all(len(e)==2 and e<=V for e in edges)
    g=defaultdict(set)
    for x,y in edges:
        assert col(x)!=col(y)
        g[x].add(y)
        g[y].add(x)
    return g


def verify_core(paths,ambient,matching):
    assert len(paths)==9 and all(len(set(p))==len(p) and len(p)%2==0 for p in paths)
    A={p[0] for p in paths}
    B={p[-1] for p in paths}
    assert len(A)==len(B)==3 and not A&B
    assert len({(p[0],p[-1]) for p in paths})==9
    assert {col(v) for v in A}=={0} and {col(v) for v in B}=={1}
    I=[v for p in paths for v in p[1:-1]]
    assert len(I)==len(set(I)) and not (A|B)&set(I)
    assert all(es(p)<=ambient for p in paths)
    used=A|B|set(I)
    V={v for e in ambient for v in e}
    mm=[v for e in matching for v in e]
    assert len(mm)==len(set(mm)) and set(mm)==V-used and matching<=ambient
    return len(used)


def match(p):
    assert len(p)%2==0
    return {edge(p[i],p[i+1]) for i in range(0,len(p),2)}


def case(w,c,d,a,b):
    paths={x:[label(x,i,w) for i in range(w+1)] for x in product(range(3),repeat=2)}
    ambient=set().union(*(es(p) for p in paths.values()))
    removed=set()
    retained={}
    for name,key,at in (("a",c,a),("b",d,b)):
        path=paths[key]
        u,v=(name,0,at%2),(name,1,1-at%2)
        U,X=path[at],path[at+3]
        # Attach the first new vertex with the opposite color.
        if col(u)==col(U): u,v=v,u
        ambient|=es([U,u,v,X])
        removed|=match(path[at+1:at+3])
        path[at+1:at+3]=[u,v]
        retained[name]={col(u):u,col(v):v}
    L,R=retained["a"][0],retained["b"][1]
    ambient.add(edge(L,R))
    size=verify_core(list(paths.values()),ambient,removed)
    assert size==9*w-3
    p1,p2=paths[c],paths[d]
    i,j=p1.index(L),p2.index(R)
    assert min(i,w-i,j,w-j)>=2
    if c==d:
        ll,rr=sorted((i,j))
        assert rr-ll>=3 and (rr-ll)%2
        match2=removed|match(p1[ll+1:rr])
        paths[c]=p1[:ll+1]+p1[rr:]
    elif c[0]==d[0]:
        row=c[0]
        other=(row,3-c[1]-d[1])
        p3=paths[other]
        match2=removed|match(p2[1:j])
        paths[c]=p1[i:]
        paths[d]=[L]+p2[j:]
        paths[other]=list(reversed(p1[:i+1]))+p3[1:]
    elif c[1]==d[1]:
        cc=c[1]
        other=(3-c[0]-d[0],cc)
        p3=paths[other]
        match2=removed|match(p1[i+1:-1])
        paths[c]=p1[:i+1]+[R]
        paths[d]=p2[:j+1]
        paths[other]=p3[:-1]+list(reversed(p2[j:]))
    else:
        k,l=c
        a2,b2=d
        m,n=3-k-a2,3-l-b2
        corner=(k,b2)
        sa,sb=paths[k,n],paths[m,b2]
        match2=removed|match(paths[corner][1:-1])
        paths[c]=p1[i:]
        paths[d]=p2[:j+1]
        paths[corner]=[L,R]
        paths[k,n]=list(reversed(p1[:i+1]))+sa[1:]
        paths[m,b2]=sb[:-1]+list(reversed(p2[j:]))
    assert verify_core(list(paths.values()),ambient,match2)<size


def main():
    counts=[0]*4
    for w in (7,9,11,13):
        for c,d in product([(0,0),(0,1),(1,0),(1,1)],repeat=2):
            for a,b in product(range(1,w-3),repeat=2):
                if c==d and (b-a<4):continue
                case(w,c,d,a,b)
                k=0 if c==d else (1 if c[0]==d[0] else (2 if c[1]==d[1] else 3))
                counts[k]+=1
    print(f"Verified the promoted core, smaller core, and exact complement matching in {sum(counts)} fixtures: {counts}.")


if __name__=="__main__":
    main()
