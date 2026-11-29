"""Check the matching-only mixed-subdivision lift construction."""
from collections import Counter
from random import Random

from verify_alternating_spokes import edges_of
from verify_cycle_chains import glue
from verify_once_subdivided import decompose
from verify_pseudoforests import arcs, forest_paths, verify


from verify_short_subdivision_cycles import insert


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
        bad, fixed = [], []
        for c in cycles:
            if comp[c[0]] != key:
                continue
            cyc = lift(c + c[:1])[:-1]
            mids = [v for v in cyc if v >= n]
            if len(mids) >= 4:
                local.extend(split(cyc, mids))
            elif len(mids) == 3:
                if all(rank(v) == (True, True) for v in mids):
                    bad.append((cyc, set(c), None))
                else:
                    local.extend(split(cyc, mids))
            else:
                assert len(mids)==2 and len(c) in (3,4)
                a,b = mids
                if len(c)==4:
                    stats["squares"] += 1
                if (deg[a]%2 and deg[b]%2 or
                    not deg[a]%2 and not deg[b]%2 and ts[a]==ts[b]!="U"):
                    local.extend(split(cyc, mids))
                    continue
                m = min(mids,key=lambda v:(not deg[v]%2,"OEU".index(ts[v])))
                if len(c)==3:
                    bad.append((cyc, set(c), m))
                    continue
                j = cyc.index(m)
                candidates = [cyc[j-1],cyc[(j+1)%len(cyc)]]
                odd = next((v for v in candidates if v in odd_core),None)
                if odd is None:
                    local.extend(split(cyc,mids+candidates))
                    stats["four"] += 1
                else:
                    fixed.append((cyc,m,odd))
        for cyc,m,odd in fixed:
            i = next(i for i,p in enumerate(local) if odd in (p[0],p[-1]))
            p = local[i]
            if p[-1]!=odd:
                p = p[::-1]
            long_arc = max(arcs(cyc,odd,m), key=len)
            local[i:i+1] = [p+[m],long_arc]
            stats["odd"] += 1
        if bad and not local:
            cyc, _, _ = bad.pop()
            local.extend(split(cyc,cyc))
            stats["seed"] += 1
        while bad:
            j, i = next((j,i) for j,(_, c,_) in enumerate(bad)
                        for i,p in enumerate(local) if c.intersection(p))
            cyc, c, m = bad.pop(j)
            p = local[i]
            if m is None:
                v = next(v for v in p if v in c)
                jv = cyc.index(v)
                m = next(cyc[(jv+k)%len(cyc)] for k in (-1,1)
                         if cyc[(jv+k)%len(cyc)] not in c)
            new = insert(p,cyc,m)
            assert new is not None
            local[i:i+1] = new
        parts.extend(local)
    paths, ns = glue(fs, parts, deg)
    graph = [frozenset(e) for e in forest]
    graph += [e for x, y in edges for e in edges_of(routes[x, y])]
    verify(ts, graph, paths)
    stats.update(paths=len(paths), splices=ns)
    return stats



def main():
    rng = Random(58309)
    total = Counter()
    for i in range(5000):
        n = rng.randint(4,22)
        edges = [(v,rng.randrange(v)) for v in range(1,n)]
        edges = sorted({tuple(sorted(e)) for e in edges} |
                       {(x,y) for x in range(n) for y in range(x+1,n)
                        if rng.random()<.28})
        order=list(range(len(edges)))
        rng.shuffle(order)
        lengths=[1 if i%2 else rng.choice((1,1,2)) for _ in edges]
        used=set()
        for j in order:
            if not used.intersection(edges[j]) and rng.random()<.84:
                lengths[j]=0
                used.update(edges[j])
        ts = [rng.choice("UUOE") for _ in range(n+sum(lengths))]
        forest=[]
        for v in range(len(ts)):
            if rng.random()<.21:
                forest.append((v,len(ts)))
                ts.append(rng.choice("UOE"))
        total += check(n,edges,lengths,ts,forest)
    square = [0,1,2,3]
    edges=[(0,1),(1,2),(2,3),(3,0)]
    assert check(4,edges,[0,1,0,1],list("OUUOUU"),[],([], [square]))["four"]==1
    edges += [(1,4)]
    assert check(5,edges,[0,1,0,1,1],list("OOOOOUUU"),[],
                 ([[1,4]],[square]))["odd"]==1
    assert all(total[k] for k in ("four","odd","squares"))
    print(dict(total))


if __name__=="__main__":
    main()
