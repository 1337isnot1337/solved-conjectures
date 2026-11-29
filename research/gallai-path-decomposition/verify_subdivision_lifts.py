"""Test the route-pairing, reserve, and parity argument."""
from collections import Counter, defaultdict
from random import Random

from verify_alternating_spokes import edges_of
from verify_cycle_chains import glue
from verify_pseudoforests import forest_paths, verify


def partition(routes, types, degrees):
    def rank(x):
        return not degrees[x]%2, types[x]=="U"
    marks=[min(p[1:-1],key=rank) for p in routes]
    arms=defaultdict(list)
    for i,p in enumerate(routes):
        arms[p[0]].append((i,0))
        arms[p[-1]].append((i,1))
    slots=[]
    for x,data in arms.items():
        data.sort()
        if len(data)%2:
            j=1 if len(data)==3 and data[1][0]==data[2][0] else 0
            slots.append((data.pop(j),))
        s=len(data)//2
        slots.extend(zip(data[:s],data[s:]))
    def parts():
        ret=[]
        for slot in slots:
            ps=[]
            for i,side in slot:
                p=routes[i] if not side else routes[i][::-1]
                ps.append(p[:p.index(marks[i])+1])
            ret.append(ps[0][::-1] + (ps[1][1:] if len(ps)>1 else []))
        return ret

    ps=parts()
    dsu={x:x for p in ps for x in (p[0],p[-1])}
    def root(x):
        while dsu[x]!=x:
            x=dsu[x]
        return x
    cap=Counter()
    for p in ps:
        a,b=p[0],p[-1]
        dsu[root(a)]=root(b)
        cap.update((a,b))
    grouped=defaultdict(list)
    for i,x in enumerate(marks):
        grouped[root(x)].append(i)
    path_roots={root(x) for x in cap if cap[x]==1}
    inserts=[]
    switches=0
    for r,inds in grouped.items():
        if r in path_roots:
            continue
        xs=[marks[i] for i in inds]
        if any(degrees[x]%2 or types[x]=="U" for x in xs):
            continue
        if sum(types[x]=="E" for x in xs)%2==0:
            continue
        if any(types[y]=="U" for i in inds for y in routes[i][1:-1]):
            continue
        i=next(i for i in inds if types[marks[i]]=="E")
        old=marks[i]
        others=[x for x in routes[i][1:-1] if x!=old]
        swap=next((x for x in others if types[x]=="O"),None)
        if swap is not None:
            marks[i]=swap
            switches+=1
        else:
            inserts.append(others[0])
    ps=parts()
    for x in inserts:
        j=next(j for j,p in enumerate(ps) if x in p)
        p=ps.pop(j)
        k=p.index(x)
        assert 0<k<len(p)-1
        ps.extend([p[:k+1],p[k:]])
    return ps,len(inserts),switches


def run(routes, types, forest):
    fs,d=forest_paths(len(types),forest)
    ps,a,b=partition(routes,types,d)
    output,joined=glue(fs,ps,d)
    graph=[e for p in routes for e in edges_of(p)]+[frozenset(p) for p in forest]
    assert len(graph)==len(set(graph))
    verify(types,graph,output)
    return len(output),joined,a,b


def main():
    rng=Random(583)
    counts=[0]*4
    loops=short=0
    for trial in range(6000):
        k=rng.randint(2,12)
        core=[(x,(x+1)%k) for x in range(k)]
        core.extend((rng.randrange(k),rng.randrange(k)) for _ in range(rng.randrange(12)))
        routes=[]
        n=k
        ones=[]
        for x,y in core:
            length=rng.randint(1 if x!=y and trial%2 else 2,5)
            if length==1:
                ones.append(n)
            loops+=x==y
            routes.append([x,*range(n,n+length),y])
            n+=length
        types=[rng.choice("UOE" if trial%3 else "OE") for _ in range(n)]
        forest=[]
        chosen={x for x in range(n) if trial%3 and rng.random()<0.2}
        for x in ones:
            if x not in chosen:
                types[x]="O"
        for x in sorted(chosen):
            forest.append((x,len(types)))
            types.append(rng.choice("UOE"))
        types[0]="O"
        counts=[x+y for x,y in zip(counts,run(routes,types,forest))]
        short+=len(ones)
    # A core triangle with exactly one E route and no U; force both repairs.
    routes=[[0,3,4,1],[1,5,6,2],[2,7,8,0]]
    assert run(routes,list("OOOEEOOOO"),[])[2:]==(1,0)
    assert run(routes,list("OOOEOOOOO"),[])[2:]==(0,1)
    assert all(counts) and loops and short
    print("6,000 fixtures: paths, splices, insertions, switches =", counts)
    print("Loop routes and one-interior routes:", loops, short)


if __name__=="__main__":
    main()
