"""Test the multigraph core construction by edge ID and exact endpoint shortage."""
from collections import Counter
from random import Random

from verify_alternating_spokes import edges_of
from verify_cycle_chains import glue
from verify_pseudoforests import arcs, forest_paths, verify
from verify_short_subdivision_cycles import insert


def core_pieces(n, edges):
    all_edges = list(edges)
    degree = Counter(v for e in edges for v in e)
    all_edges.extend((x, n) for x in range(n) if degree[x] % 2)
    adj = [set() for _ in range(n+1)]
    for i, (a, b) in enumerate(all_edges):
        adj[a].add(i)
        adj[b].add(i)
    paths, cycles = [], []
    for a in range(n+1):
        while adj[a]:
            v = a
            visits = {v: 0}
            route = []
            while True:
                i = min(adj[v] - ({route[-1][0]} if route else set()))
                x, y = all_edges[i]
                w = y if x == v else x
                route.append((i, v, w))
                if w in visits:
                    cycle = route[visits[w]:]
                    break
                visits[w] = len(route)
                v = w
            for i, v, w in cycle:
                adj[v].remove(i)
                if v != w:
                    adj[w].remove(i)
            assert len({v for _,v,_ in cycle}) == len(cycle)
            if any(v == n for _, v, _ in cycle):
                j = next(j for j, (_, v, _) in enumerate(cycle) if v == n)
                ordered = cycle[j:]+cycle[:j]
                paths.append(ordered[1:-1])
            else:
                cycles.append(cycle)
    assert sorted(i for p in paths+cycles for i,_,_ in p) == list(range(len(edges)))
    assert sorted(v for p in paths for v in (p[0][1],p[-1][2])) == sorted(
        x for x in range(n) if degree[x] % 2)
    return paths, cycles


def check(n, edges, lengths, rng, force_u=False):
    routes = []
    next_v = n
    for (a,b), k in zip(edges,lengths):
        routes.append([a,*range(next_v,next_v+k),b])
        next_v += k
    ts = ["U" if force_u else rng.choice("UUOE") for _ in range(next_v)]
    fs_edges = []
    for v in range(next_v):
        if not force_u and rng.random() < .20:
            fs_edges.append((v,len(ts)))
            ts.append(rng.choice("UOE"))
    # Keep the all-U core but connect it to a terminal through a leaf.
    if force_u:
        fs_edges.append((0,len(ts)))
        ts.append("O")
    fs, deg = forest_paths(len(ts),fs_edges)

    def lift(p):
        route = [p[0][1]]
        for i,a,b in p:
            r = routes[i] if routes[i][0] == a else routes[i][::-1]
            route.extend(r[1:])
        return route

    def pair(c,candidates):
        candidates = sorted(candidates,key=lambda v:(not deg[v]%2,ts[v]=="U"))
        a,b = candidates[:2]
        if not deg[a]%2 and not deg[b]%2:
            a,b = next(((x,y) for i,x in enumerate(candidates)
                        for y in candidates[i+1:] if ts[x]==ts[y]!="U"), (a,b))
        return arcs(c,a,b)

    paths,cycles = core_pieces(n,edges)
    parts, waiting = list(map(lift,paths)), []
    stats = Counter()
    for p in cycles:
        c = lift(p)[:-1]
        mids = [x for x in c if x >= n]
        case = len(mids) == 3 and all(not deg[x]%2 and ts[x]=="U" for x in mids)
        if len(mids) == 2:
            stats["loops" if len(p)==1 else "digons"] += 1
            a,b = mids
            case = not (deg[a]%2 and deg[b]%2 or
                        not deg[a]%2 and not deg[b]%2 and ts[a]==ts[b]!="U")
        if case:
            waiting.append((c,mids))
        else:
            parts.extend(pair(c,mids))
    if not parts and waiting:
        j = next((j for j,(c,_) in enumerate(waiting) if len(c)>=4),None)
        if j is None:
            assert n==1
            # Use the independently checked bouquet local construction.
            from verify_full_cactus import local
            if len(waiting)==1:
                c,_ = waiting[0]
                from verify_pseudoforests import unicyclic
                if all(ts[v]=="U" for v in c) and not fs_edges:
                    ts[c[0]] = "O"  # Connect the sole private component to a terminal.
                final, splices = unicyclic(ts,fs_edges,c)
                graph = [e for r in routes for e in edges_of(r)]
                verify(ts,graph+list(map(frozenset,fs_edges)),final)
                stats.update(paths=len(final),splices=splices,bouquet=1)
                return stats
            else:
                parts,_ = local([c for c,_ in waiting],ts,deg)
            waiting.clear()
            stats["bouquet"] += 1
        else:
            c,_ = waiting.pop(j)
            parts.extend(pair(c,c))
            stats["seed"] += 1
    while waiting:
        j,i = next((j,i) for j,(c,_) in enumerate(waiting)
                   for i,p in enumerate(parts) if set(c).intersection(p))
        c,mids = waiting.pop(j)
        p = parts[i]
        if len(mids)==3:
            v = next(v for v in p if v in c)
            jv = c.index(v)
            m = next(c[(jv+k)%len(c)] for k in (-1,1)
                     if c[(jv+k)%len(c)] in mids)
        else:
            m = min(mids,key=lambda v:(not deg[v]%2, "OEU".index(ts[v])))
        new = insert(p,c,m)
        assert new is not None
        parts[i:i+1] = new
        stats["odd_two_contacts"] += bool(deg[m]%2 and len(set(c)&set(p))==2)
    glued,s = glue(fs,parts,deg)
    graph = [e for route in routes for e in edges_of(route)]
    graph.extend(map(frozenset,fs_edges))
    verify(ts,graph,glued)
    stats.update(paths=len(glued),splices=s)
    return stats


def main():
    rng = Random(58308)
    total = Counter()
    for i in range(4000):
        n = rng.randint(1,12)
        edges = [(v,rng.randrange(v)) for v in range(1,n)]
        edges.extend((rng.randrange(n),rng.randrange(n))
                     for _ in range(rng.randint(2,45)))
        lengths = [int(x==y)+rng.choice((1,1,1,2,3)) for x,y in edges]
        total += check(n,edges,lengths,rng)
    total += check(1,[(0,0)]*5,[2]*5,rng,force_u=True)
    total += check(2,[(0,1)]*6,[1]*6,rng,force_u=True)
    assert all(total[k] for k in ("loops","digons","bouquet","seed","odd_two_contacts"))
    print(dict(total))


if __name__ == "__main__":
    main()
