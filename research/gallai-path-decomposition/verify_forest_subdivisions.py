"""Check the direct-edge forest lift construction."""
from collections import Counter
from random import Random

from verify_alternating_spokes import edges_of
from verify_cycle_chains import glue
from verify_once_subdivided import decompose
from verify_pseudoforests import arcs, forest_paths, verify


def check(n, edges, lengths, ts, forest, skeleton=None):
    fs, deg = forest_paths(len(ts), forest)
    skel, cycles = decompose(n, edges) if skeleton is None else skeleton
    routes = {}
    next_v = n
    for (x, y), k in zip(edges, lengths):
        mids = list(range(next_v, next_v+k))
        routes[x, y], routes[y, x] = [x, *mids, y], [y, *mids[::-1], x]
        next_v += k

    def lift(p):
        return [p[0]] + [v for e in zip(p, p[1:]) for v in routes[e][1:]]

    def rank(v):
        return deg[v] % 2 == 0, ts[v] == "U"

    def split(c, cand):
        cand = sorted(cand, key=rank)
        a, b = cand[:2]
        if not (deg[a] % 2 or deg[b] % 2):
            a, b = next(((x, y) for i, x in enumerate(cand) for y in cand[i+1:]
                         if ts[x] == ts[y] != "U"), (a, b))
        return arcs(c, a, b)

    odd_core = {x for p in skel for x in (p[0],p[-1])}
    # Group by connected core component; components may have no good piece.
    comp = list(range(n))
    for x, y in edges:
        a, b = comp[x], comp[y]
        comp = [a if t == b else t for t in comp]
    stats = Counter()
    parts = []
    for key in set(comp):
        local = [lift(p) for p in skel if comp[p[0]] == key]
        fixed = []
        for c in cycles:
            if comp[c[0]]!=key:
                continue
            cyc = lift(c+c[:1])[:-1]
            mids = [x for x in cyc if x>=n]
            flags = [rank(x) for x in mids]
            mark = None
            if len(mids)==1:
                assert deg[mids[0]]%2 or ts[mids[0]]=="O"
                mark = mids[0]
                stats["single"] += 1
            elif len(mids)==2:
                a,b = mids
                if not (deg[a]%2 and deg[b]%2 or
                        not deg[a]%2 and not deg[b]%2 and ts[a]==ts[b]!="U"):
                    mark = min(mids,key=lambda v:(not deg[v]%2,"OEU".index(ts[v])))
            elif len(mids)==3 and all(q==(True,True) for q in flags):
                mark = mids[0]
            if mark is None:
                local.extend(split(cyc,mids))
                continue
            (a,b), = [tuple(e) for e,route in routes.items()
                      if e[0]<e[1] and mark in route]
            if a in odd_core or b in odd_core:
                fixed.append((cyc,mark,a if a in odd_core else b))
            else:
                local.extend(split(cyc,mids+[a,b]))
                stats["even"] += 1
        for cyc,m,odd in fixed:
            i = next(i for i,p in enumerate(local) if odd in (p[0],p[-1]))
            p = local[i]
            if p[-1]!=odd:
                p = p[::-1]
            short,long = sorted(arcs(cyc,odd,m),key=lambda arc: sum(v<n for v in arc))
            assert sum(v<n for v in short)==1
            local[i:i+1] = [p+short[1:],long]
            stats["odd"] += 1
        parts.extend(local)
    paths, ns = glue(fs, parts, deg)
    graph = [frozenset(e) for e in forest]
    graph += [e for x, y in edges for e in edges_of(routes[x, y])]
    verify(ts, graph, paths)
    stats.update(paths=len(paths), splices=ns)
    return stats




def main():
    rng = Random(58310)
    total = Counter()
    for i in range(5000):
        n = 2*rng.randint(3, 13)
        # Start with a Hamilton cycle plus a disjoint non-cycle perfect matching.
        edges = {tuple(sorted((x,(x+1)%n))) for x in range(n)}
        while True:
            order=list(range(n))
            rng.shuffle(order)
            match={tuple(sorted(e)) for e in zip(order[::2],order[1::2])}
            if not edges.intersection(match):
                break
        edges |= match
        # Optional disjoint extra chords create even vertices.
        pairs=list(range(n))
        rng.shuffle(pairs)
        even=set()
        for a,b in zip(pairs[::2],pairs[1::2]):
            e=tuple(sorted((a,b)))
            if rng.random()<.12 and e not in edges:
                even.update(e)
                edges.add(e)
        edges=sorted(edges)
        roots=list(range(n))
        order=list(range(len(edges)))
        rng.shuffle(order)
        lens=[None]*len(edges)
        even_used=set()
        for j in order:
            a,b=edges[j]
            x,y=roots[a],roots[b]
            if x!=y and (rng.random()<.85 or a in even and b in even and
                         even_used.intersection((a,b))):
                lens[j]=0
                roots = [x if q==y else q for q in roots]
            else:
                if a in even and b in even:
                    if even_used.intersection((a,b)):
                        break
                    even_used.update((a,b))
                lens[j]=rng.choice((1,1,2,3))
        else:
            ts=[rng.choice("UUOE") for _ in range(n+sum(lens))]
            forest=[]
            for v in range(len(ts)):
                if rng.random()<.20:
                    forest.append((v,len(ts)))
                    ts.append(rng.choice("UOE"))
            m=n
            for (a,b),k in zip(edges,lens):
                if k==1 and roots[a]==roots[b]:
                    ts[m]="O"
                m+=k
            total+=check(n,edges,lens,ts,forest)
            total["cores"]+=1
    # One-interior cycle on two even core endpoints: its O pays at least one type.
    assert check(3,[(0,1),(1,2),(2,0)],[0,0,1],list("UUUO"),[],
                 ([],[[0,1,2]]))["even"]==1
    # Two interiors on the square, including an O midpoint on its even-even edge.
    es=[(0,1),(1,2),(2,3),(3,0),(2,4),(4,3)]
    assert check(5,es,[1,0,1,0,2,0],list("UUUUUOEUU"),[],
                 ([[2,4,3]],[[0,1,2,3]]))["even"]==1
    assert all(total[k] for k in ("single","odd","even"))
    print(dict(total))


if __name__=="__main__":
    main()
