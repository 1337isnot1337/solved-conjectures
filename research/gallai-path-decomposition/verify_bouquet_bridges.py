"""Verify bridge splicing for several arbitrarily attached cycle bouquets."""
from collections import Counter, defaultdict
from random import Random

from verify_alternating_spokes import edges_of
from verify_hub_splices import join
from verify_pseudoforests import arcs, forest_paths, verify


def attach(types, forest, bouquets):
    fs, degrees = forest_paths(len(types),forest)
    local = []
    chosen_odd = set()
    for group in bouquets:
        picks = []
        for p in group:
            v = min(p[1:],key=lambda x:(degrees[x]%2==0,types[x]=="U"))
            picks.append(v)
        odd = {x for x in picks if degrees[x]%2}
        if not odd:
            reserves = [tuple(p[1:3]) for p in group]
            local.extend(join(group,reserves,types))
            continue
        chosen_odd.update(odd)
        arms = [arcs(p,p[0],x) for p,x in zip(group,picks)]
        for i,(_,r) in enumerate(arms):
            l,_ = arms[(i+1)%len(arms)]
            local.append(r[::-1]+l[1:])

    links = {}
    for i,p in enumerate(fs+local):
        for side,x in enumerate((p[0],p[-1])):
            if x in chosen_odd:
                links.setdefault((x,i<len(fs)),(i,side))
    splice = {}
    for x in chosen_odd:
        a,b = links[x,True],links[x,False]
        splice[a],splice[b]=b,a
    pieces=fs+local
    visited=set()
    paths=[]
    for i,p in enumerate(pieces):
        for side in range(2):
            if i in visited or (i,side) in splice:
                continue
            j,s=i,side
            path=[]
            while True:
                assert j not in visited
                visited.add(j)
                piece=pieces[j][::-1] if s else pieces[j]
                path.extend(piece if not path else piece[1:])
                if (j,1-s) not in splice:
                    break
                j,s=splice[j,1-s]
            paths.append(path)
    assert len(visited)==len(pieces)
    double=sum((i,0) in splice and (i,1) in splice for i in range(len(fs)))
    return paths,len(chosen_odd),double


def main():
    rng=Random(583)
    checked=splices=doubled=0
    for _ in range(5500):
        k=rng.randint(2,13)
        groups=[]
        cells=[]
        u=0
        for _ in range(k):
            if rng.random()<0.22:
                cells.append([u])
                u+=1
                continue
            h=u
            u+=1
            cluster=[[h]]
            for _ in range(rng.randint(2,7)):
                length=rng.randint(2,5)
                cluster.append([h,*range(u,u+length)])
                u+=length
            cells.append(sorted(set(sum(cluster,[]))))
            groups.append(cluster[1:])
        forest=[(rng.choice(cells[rng.randrange(i)]),rng.choice(cells[i]))
                for i in range(1,k)]
        ts=[rng.choice("UUOEE") for _ in range(u)]
        ts[rng.randrange(u)]="O"
        graph=[frozenset(e) for e in forest]
        graph.extend(e for g in groups for p in g for e in edges_of(p+[p[0]]))
        assert len(set(graph))==len(graph)
        ps,a,b=attach(ts,forest,groups)
        verify(ts,graph,ps)
        checked+=len(ps)
        splices+=a
        doubled+=b
    assert doubled>0
    print(f"5,500 bouquet forests; {checked:,} paths; {splices:,} splices, "
          f"{doubled:,} forest paths joined at both ends")


if __name__=="__main__":
    main()
