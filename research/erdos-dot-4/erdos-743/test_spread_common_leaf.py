"""Verify the spread fixture and its explicit return to common leaves."""
from collections import Counter
from itertools import combinations,pairwise
from test_common_endpoint_switches import ordered
from test_full_donor_stars import common_endpoint_paths
from test_common_leaf_exchange import profile

def edges(p):
    assert len(p)==len(set(p))
    return tuple(sorted(tuple(sorted(ab)) for ab in pairwise(p)))

def check(m):
    h=(m-1)//2
    old={len(es):ordered(es,m) for es in common_endpoint_paths(m)}
    p=old.copy()
    for e in range(2,h+1):
        E=m-e;u,v=p[e],p[E]
        p[e],p[E]=u[1:]+[v[-2]],[u[1]]+v[:-1]
    deg=Counter(v for trail in p.values() for v in (trail[0],trail[-1]))
    pack=lambda:tuple(edges(p[e]) for e in range(1,m))
    old_pack=pack()
    assert sorted(e for c in old_pack for e in c)==list(combinations(range(m),2))
    d=profile(old_pack,m)
    assert d==tuple(h-deg[v]//2 for v in range(m))
    assert min(d)>=h-2 and all(x in (0,2,4) for x in deg.values())
    for e in range(h,1,-1):
        E=m-e
        u,v=edges(p[e]),edges(p[E])
        new_u,new_v=edges(old[e]),edges(old[E])
        assert len(set(u)-set(new_u))==len(set(v)-set(new_v))==1
        assert set(u)-set(new_u)==set(new_v)-set(v)
        assert set(v)-set(new_v)==set(new_u)-set(u)
        p[e],p[E]=old[e],old[E]
    assert profile(pack(),m)[0]==profile(pack(),m)[m-1]==0
    return min(d)

if __name__=='__main__':
    orders=list(range(5,100,2))
    counts=[check(m) for m in orders]
    print('PASS on',len(orders),'odd orders 5..99, reversal and exact initial deficiency')
    print('First 8 initial deficiencies:',counts[:8])
