"""Check once-subdivided core lift certificates."""
from collections import Counter, defaultdict
from random import Random

from verify_alternating_spokes import edges_of
from verify_cycle_chains import glue
from verify_pseudoforests import arcs, forest_paths, verify


def decompose(n, edges):
    adj=defaultdict(set)
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    for x in range(n):
        if len(adj[x])%2:
            adj[x].add(n)
            adj[n].add(x)
    paths,cycles=[],[]
    while (a:=next((x for x in adj if adj[x]),None)) is not None:
        p=[a]
        visited={a:0}
        while True:
            b=next(x for x in sorted(adj[p[-1]]) if len(p)==1 or x!=p[-2])
            if b in visited:
                c=p[visited[b]:]
                break
            visited[b]=len(p)
            p.append(b)
        assert len(c)>=3
        for x,y in zip(c,c[1:]+c[:1]):
            adj[x].remove(y)
            adj[y].remove(x)
        if n in c:
            k=c.index(n)
            paths.append(c[k+1:]+c[:k])
        else:
            cycles.append(c)
    return paths,cycles


def check(n, edges, types, forest):
    fs,deg=forest_paths(len(types),forest)
    skel,cycles=decompose(n,edges)
    interiors={frozenset(e):n+i for i,e in enumerate(edges)}
    def lift(p):
        result=[p[0]]
        for x,y in zip(p,p[1:]):
            result.extend((interiors[frozenset((x,y))],y))
        return result
    parts=[lift(p) for p in skel]
    spare=[x for x in range(n) if not deg[x]%2 and types[x]=="U" and
           all(x not in (p[0],p[-1]) for p in skel)]
    def rank(x):
        return not deg[x]%2,types[x]=="U"
    exceptional=[]
    for c in cycles:
        p=lift(c+c[:1])[:-1]
        choices=sorted(p[1::2],key=rank)
        a,b=choices[:2]
        if len(choices)==3 and all(rank(x)==(True,True) for x in choices):
            exceptional.append((c,p,choices))
            continue
        if not deg[a]%2 and not deg[b]%2:
            same=next(((x,y) for i,x in enumerate(choices) for y in choices[i+1:]
                       if types[x]==types[y]!="U"),None)
            if same:
                a,b=same
        parts.extend(arcs(p,a,b))
    pairs=reserves=0
    while exceptional:
        c,p,choices=exceptional.pop()
        z=next((i for i,(h,_,_) in enumerate(exceptional) if set(c)&set(h)),None)
        if z is None:
            assert spare
            spare.pop()
            parts.extend(arcs(p,*choices[:2]))
            reserves+=1
        else:
            h,q,other=exceptional.pop(z)
            common=set(c)&set(h)
            assert len(common)==1
            hub=next(iter(common))
            a,b=arcs(p,hub,choices[0])
            d,e=arcs(q,hub,other[0])
            parts.extend((a[::-1]+e[1:],b[::-1]+d[1:]))
            pairs+=1
    paths,ns=glue(fs,parts,deg)
    graph=[frozenset(e) for e in forest]
    graph.extend(e for (x,y) in edges for e in edges_of(lift([x,y])))
    verify(types,graph,paths)
    return len(paths),ns,pairs,reserves


def main():
    rng=Random(583)
    p=s=0
    for i in range(6500):
        n=rng.randint(5,20)
        edges=[(x,y) for x in range(n) for y in range(x+1,n)
               if ((x-y)%2 if i%2 else (x%5-y%5)%5 in (1,4)) and rng.random()<.35]
        ts=[rng.choice("UOE") for _ in range(n+len(edges))]
        forest=[]
        for x in range(len(ts)):
            if rng.random()<.25:
                forest.append((x,len(ts)))
                ts.append(rng.choice("UOE"))
        np,ns,pp,rr=check(n,edges,ts,forest)
        assert not (pp or rr)
        p+=np
        s+=ns
    assert check(3,[(0,1),(1,2),(2,0)],list("UOOUUU"),[])[3]==1
    assert check(5,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)],
                 list("OOOOOUUUUUU"),[])[2]==1
    print(f"6,500 sampled cores, {p:,} paths, {s:,} splices; two explicit triangle repairs")


if __name__=="__main__":
    main()
