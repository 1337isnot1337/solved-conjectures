"""Check cycle-chain repairs and their compatibility with bridge splicing."""
from random import Random
from collections import Counter

from verify_alternating_spokes import edges_of
from verify_pseudoforests import arcs, forest_paths, verify


def routes(cycles, vertices):
    p,q=[vertices[0]],[vertices[0]]
    for c,a,b in zip(cycles,vertices,vertices[1:]):
        x,y=arcs(c,a,b)
        p+=x[1:]
        q+=y[1:]
    return p,q


def local(cycles, ports, types, degrees):
    ends=[[x for x in c if x!=port]
          for c,port in [(cycles[0],ports[0]),(cycles[-1],ports[-1])]]
    a,b=[min(xs,key=lambda x:(not degrees[x]%2,types[x]=="U")) for xs in ends]
    if degrees[a]%2 or degrees[b]%2 or {types[a],types[b]}!={"O","E"}:
        return list(routes(cycles,[a,*ports,b])), "normal"
    support=set(sum(cycles,[]))
    if any(types[x]=="U" and not degrees[x]%2 for x in support):
        return list(routes(cycles,[a,*ports,b])), "spare"
    if types[a]=="O":
        cycles,ports,ends=list(reversed(cycles)),list(reversed(ports)),ends[::-1]
        a,b=b,a
    alt=next((x for x in ends[0] if types[x]=="O"),None)
    if alt is not None:
        return list(routes(cycles,[alt,*ports,b])), "reselect"
    x,y=ends[0][:2]
    assert types[x]==types[y]=="E"
    v=ports[0]
    u,w=arcs(cycles[0],x,y)
    if v not in w:
        u,w=w,u
    j=w.index(v)
    p,q=routes(cycles[1:],ports+[b])
    return [u,w[:j]+p,w[j+1:][::-1]+q], "triangle"


def glue(forest_parts, local_parts, degrees):
    ps=forest_parts+local_parts
    n=len(forest_parts)
    visits={}
    for i,p in enumerate(ps):
        for side,x in enumerate((p[0],p[-1])):
            if degrees[x]%2:
                visits.setdefault((x,i<n),(i,side))
    transitions={}
    for (x,is_forest),slot in visits.items():
        if is_forest and (x,False) in visits:
            other=visits[x,False]
            transitions[slot]=other
            transitions[other]=slot
    used=set()
    paths=[]
    for i,p in enumerate(ps):
        for side in range(2):
            if i in used or (i,side) in transitions:
                continue
            path=[]
            k,s=i,side
            while True:
                assert k not in used
                used.add(k)
                p=ps[k][::-1] if s else ps[k]
                path.extend(p if not path else p[1:])
                if (k,1-s) not in transitions:
                    break
                k,s=transitions[k,1-s]
            paths.append(path)
    assert len(used)==len(ps)
    return paths,len(transitions)//2


def main():
    rng=Random(583)
    kinds=Counter()
    count=splices=0
    for trial in range(6000):
        chains=[]
        components=[]
        n=0
        for _ in range(rng.randint(1,5)):
            if rng.random()<0.25:
                components.append([n])
                n+=1
                continue
            cells=[]
            ports=[]
            for j in range(rng.randint(2,8)):
                k=rng.randint(2 if j else 3,5)
                c=list(range(n,n+k))
                n+=k
                if j:
                    c.insert(0,ports[-1])
                cells.append(c)
                ports.append(rng.choice(c[1:] if j else c))
            ports.pop()
            chains.append((cells,ports))
            components.append(sorted(set(sum(cells,[]))))
        forest=[(rng.choice(components[rng.randrange(i)]),rng.choice(components[i]))
                for i in range(1,len(components))]
        fs,deg=forest_paths(n,forest)
        types=[rng.choice("UOE") for _ in range(n)]
        if trial%3==0:
            types=["O"]*n
            for cs,ports in chains:
                for x in cs[0]:
                    if x!=ports[0]:
                        types[x]="E"
        types[rng.randrange(n)]="O"
        ls=[]
        graph=[frozenset(e) for e in forest]
        for cs,ports in chains:
            graph.extend(e for c in cs for e in edges_of(c+[c[0]]))
            pieces,kind=local(cs,ports,types,deg)
            ls.extend(pieces)
            kinds[kind]+=1
        assert len(graph)==len(set(graph))
        output,joined=glue(fs,ls,deg)
        verify(types,graph,output)
        count+=len(output)
        splices+=joined
    assert all(kinds[k] for k in ("normal","spare","reselect","triangle"))
    print(f"6,000 fixtures: {count:,} paths; {splices:,} splices; {dict(kinds)}")


if __name__=="__main__":
    main()
