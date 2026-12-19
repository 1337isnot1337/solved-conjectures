"""Check the flexible-degree bound and resulting double-star exchanges."""
from collections import Counter
from itertools import combinations
from test_full_donor_stars import packings, signature, tree
from test_unmatched_path import edge

def capacities(p,m):
    degrees=[{v:sum(v in e for e in es) for v in range(m)} for es in p]
    good={}
    for v in range(m):
        sums={0:()}
        for i,d in enumerate(degrees):
            if d[v]: sums.update({s+d[v]:u+(i,) for s,u in sums.items()})
        if len(sums)==m:
            good[v]=sums
    return good

def verify(p,m):
    good=capacities(p,m)
    assert len(good)>=2
    v=min(good)
    all_edges=set(combinations(range(m+1),2))
    for t,indices in good[v].items():
        removed=set()
        got=set()
        for i,es in enumerate(p):
            donated={a if b==v else b for a,b in es if v in (a,b) and i in indices}
            assert not removed&donated
            removed|=donated
            mapped={edge(m if c==v and donated else c,m if d==v and donated else d) for c,d in es}
            assert got.isdisjoint(mapped) and len(es)==len(mapped)
            got|=mapped
        top={edge(m,w) for w in range(m) if w not in removed}|{edge(v,w) for w in removed}
        deg=Counter(w for e in top for w in e)
        assert len(removed)==t and deg[v]==t+1 and deg[m]==m-t
        assert deg.keys()==set(range(m+1)) and all(deg[w]==1 for w in range(m) if w!=v)
        assert got.isdisjoint(top) and got|top==all_edges

if __name__=='__main__':
    for m in range(2,7):
        for cnt,p in enumerate(packings(m),1):
            verify(p,m)
        print("m=",m,"fixed labeled packings checked up to largest-tree normalization:",cnt)
