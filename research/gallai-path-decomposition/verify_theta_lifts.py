"""Check generalized theta routes, parity repairs, and the full glued budget."""
from random import Random
from collections import Counter

from verify_alternating_spokes import edges_of
from verify_cycle_chains import glue
from verify_pseudoforests import forest_paths, verify


def construct(routes, ts, deg):
    k=len(routes)
    m=k//2
    a,b=routes[0][0],routes[0][-1]
    def rank(x):
        return not deg[x]%2,ts[x]=="U"
    candidates={i:min(p[1:-1],key=rank)
                for i,p in enumerate(routes) if len(p)>2}
    picked=dict(sorted(candidates.items(),key=lambda q:rank(q[1]))[:m])
    def build(picked):
        marks=list(picked.values())
        arms={}
        for i,x in picked.items():
            p=routes[i]
            j=p.index(x)
            arms[x]=(p[:j+1][::-1],p[j:][::-1])
        order=[a,*marks,b] if k%2 else [*marks,marks[0]]
        unused=[p for i,p in enumerate(routes) if i not in picked]
        return [(arms[x][0][:-1] if x in arms else [])+p+
                (arms[y][1][1:] if y in arms else [])
                for x,y,p in zip(order,order[1:],unused)]
    if k%2:
        return build(picked),"odd"

    marks=set(picked.values())
    evenu={x for p in routes for x in p if ts[x]=="U" and not deg[x]%2}
    if len(evenu-marks)<len(evenu&marks):
        assert [a,b] in routes
        ps,_=construct([p for p in routes if len(p)>2],ts,deg)
        return ps+[[a,b]],"shortfall"
    if (all(ts[x]!="U" and deg[x]%2==0 for x in marks)
            and sum(ts[x]=="E" for x in marks)%2 and not evenu):
        unmarked={x for p in routes for x in p[1:-1]}-marks
        es=[x for x in sorted(unmarked) if ts[x]=="E"]
        if es:
            ps=build(picked)
            x=es[0]
            j=next(i for i,p in enumerate(ps) if x in p)
            p=ps.pop(j)
            h=p.index(x)
            assert 0<h<len(p)-1 and not deg[x]%2
            return ps+[p[:h+1],p[h:]],"split"
        j=next(i for i,x in picked.items() if ts[x]=="E")
        h=next(i for i in candidates if i not in picked)
        assert ts[candidates[h]]=="O"
        del picked[j]
        picked[h]=candidates[h]
        return build(picked),"exchange"
    return build(picked),"even"


def test(routes, ts, forest):
    fs,deg=forest_paths(len(ts),forest)
    local,case=construct(routes,ts,deg)
    ps,joined=glue(fs,local,deg)
    graph=[e for p in routes for e in edges_of(p)]+[frozenset(e) for e in forest]
    assert len(graph)==len(set(graph))
    verify(ts,graph,ps)
    return case, len(ps), joined


def main():
    rng=Random(583)
    counts=Counter()
    paths=splices=0
    for trial in range(10000):
        k=rng.randint(3,20)
        routes=[]
        n=2
        forced=trial%11==0
        parity=not forced and trial%13 in (0,1)
        if forced or rng.random()<0.4:
            routes.append([0,1])
        for _ in range(len(routes),k):
            size=1 if forced else rng.randint(1,5)
            routes.append([0,*range(n,n+size),1])
            n+=size
        forest=[]
        for x in range(n):
            if rng.random()<0.25 and (not forced or x<2) and not parity:
                forest.append((x,n))
                n+=1
        ts=[rng.choice("UOE") for _ in range(n)]
        if forced:
            ts=["O","E"]+["U"]*(n-2)
        if parity:
            ts=["O"]*n
            ts[next(p[1] for p in routes if len(p)>2)]="E"
            if trial%13==1:
                ts[next(p[1] for p in routes[::-1] if len(p)>2)]="E"
                ts[next(p[1] for p in routes if len(p)>2 and p[1]!=2)]="E"
        case,count,joined=test(routes,ts,forest)
        counts[case]+=1
        paths+=count
        splices+=joined
    rs=[[0,1],[0,2,1],[0,3,1],[0,4,1]]
    assert test(rs,list("OEUUU"),[])[0]=="shortfall"
    assert test(rs,list("UEUUUO"),[(0,5)])[0]=="shortfall"
    assert test(rs,list("OOEOO"),[])[0]=="exchange"
    assert test([[0,1],[0,2,3,1],[0,4,1],[0,5,1]],
                list("OOEEOO"),[])[0]=="split"
    assert all(counts[k] for k in ("odd","even","shortfall","exchange"))
    print(f"10,000 fixtures, {paths:,} paths, {splices:,} splices; {dict(counts)}")


if __name__=="__main__":
    main()
