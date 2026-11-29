"""Verify the cactus splice construction, including all-U triangle cuts."""

from collections import Counter, defaultdict
from random import Random

from verify_alternating_spokes import edges_of
from verify_pseudoforests import pair_cost, arcs, verify
from itertools import combinations


def partition(types, forest, cycles, reserve_cuts=None):
    reserve_cuts = reserve_cuts or {}
    adj = defaultdict(list)
    for x,y in forest:
        adj[x].append(y)
        adj[y].append(x)
    trans = {}
    def join(x,a,b):
        assert (x,a) not in trans and (x,b) not in trans
        trans[x,a],trans[x,b] = b,a
    for x,xs in list(adj.items()):
        for a,b in zip(xs[::2],xs[1::2]):
            join(x,a,b)
    forest_adj = {x:arr[:] for x,arr in adj.items()}
    counts = Counter()
    for i,c in enumerate(cycles):
        odds = [x for x in c if len(forest_adj.get(x,())) % 2]
        all_u_triangle = len(c) == 3 and all(types[x] == "U" for x in c)
        if i in reserve_cuts:
            x,y = reserve_cuts[i]
            assert not odds and types[x] == types[y] == "U" and forest_adj.get(x)
            all_u_triangle = True
            counts["triangle cut"] += 1
        elif len(odds) >= 2:
            x,y = odds[:2]
            counts["two odd"] += 1
        elif odds:
            x = odds[0]
            y = min((z for z in c if z != x),key=lambda z:types[z]=="U")
            counts["one odd"] += 1
        elif all_u_triangle:
            x = next(z for z in c if forest_adj.get(z))
            y = next(z for z in c if z != x)
            counts["triangle cut"] += 1
        else:
            x,y = min(combinations(c,2),key=lambda s:pair_cost(*(types[z] for z in s)))
            counts["parallel pair"] += 1
        a,b = arcs(c,x,y)
        for p in (a,b):
            for u,v in zip(p,p[1:]):
                assert v not in adj[u]
                adj[u].append(v)
                adj[v].append(u)
            for prev,root,nxt in zip(p,p[1:],p[2:]):
                join(root,prev,nxt)
        if odds:
            join(x,forest_adj[x][-1],a[1])
            if len(odds)>=2:
                join(y,forest_adj[y][-1],a[-2])
        elif all_u_triangle:
            e,f = forest_adj[x][:2]
            assert trans.pop((x,e)) == f and trans.pop((x,f)) == e
            join(x,e,a[1])
            join(x,f,b[1])

    starts = [(x,y) for x,ys in adj.items() for y in ys if (x,y) not in trans]
    paths = []
    used = set()
    for x,y in starts:
        if frozenset((x,y)) in used:
            continue
        p = [x,y]
        while (p[-1],p[-2]) in trans:
            z = trans[p[-1],p[-2]]
            assert z not in p, p
            p.append(z)
        paths.append(p)
        es = set(edges_of(p))
        assert not used & es
        used |= es
    assert len(used)*2 == sum(map(len,adj.values()))
    return paths, counts


def fixture(rng):
    # Replace each vertex of a random tree by a vertex-disjoint cycle or a singleton.
    k = rng.randint(2,15)
    tree = [(rng.randrange(i),i) for i in range(1,k)]
    n=0
    nodes=[]
    cycles=[]
    for i in range(k):
        size = rng.choice([1,1,3,3,3,4,5,6])
        node = list(range(n,n+size))
        n += size
        nodes.append(node)
        if size>1:
            cycles.append(node)
    if rng.random() < 0.65:
        forest = [(nodes[x][0],nodes[y][0]) for x,y in tree]
    else:
        forest = [(rng.choice(nodes[x]),rng.choice(nodes[y])) for x,y in tree]
    types = [rng.choice("UUUUOE") for _ in range(n)]
    types[rng.randrange(n)] = "O"
    return types,forest,cycles


def main():
    rng=Random(583)
    total=0
    branches=Counter()
    for _ in range(7500):
        ts,f,cs=fixture(rng)
        graph=[frozenset(e) for e in f]+[e for c in cs for e in edges_of(c+[c[0]])]
        assert len(graph)==len(set(graph))
        ps,out=partition(ts,f,cs)
        verify(ts,graph,ps)
        branches.update(out)
        total+=len(ps)
    for k in range(1,81):
        # Every triangle splits the same original forest path.
        cs=[list(range(1+3*i,4+3*i)) for i in range(k)]
        line=[0,*[c[0] for c in cs],3*k+1]
        f=list(zip(line,line[1:]))
        ts=["O"]+list("U"*(3*k))+["O"]
        graph=edges_of(line)+[e for c in cs for e in edges_of(c+[c[0]])]
        ps,out=partition(ts,f,cs)
        assert out=={"triangle cut":k}
        assert len(ps)==k+1
        verify(ts,graph,ps)
    for k in range(2,82):
        f=[]
        cs=[]
        reserve={}
        ts=["O"]+["U"]*(4*k)
        for i in range(k):
            x,y,a,b=range(1+4*i,5+4*i)
            f.extend([(x,a),(x,b)])
            cs.append([0,x,y])
            reserve[i]=(x,y)
        graph=[frozenset(e) for e in f]+[e for c in cs for e in edges_of(c+[0])]
        ps,out=partition(ts,f,cs,reserve)
        assert out=={"triangle cut":k}
        verify(ts,graph,ps)
    print("80 shared-hub examples with disjoint cut reserves")
    print(f"7,500 cacti, {total:,} paths, {dict(branches)}")
    print("80 multiple cuts of one original forest path")


if __name__ == "__main__":
    main()
