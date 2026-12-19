"""Check ingredients of the root-free four-center graft obstruction."""
from collections import defaultdict
from test_full_donor_stars import common_endpoint_paths

for r in (12,13,16,24):
    m=3+8*r
    n_wedges=0
    for es in common_endpoint_paths(m):
        adj=defaultdict(set)
        for u,v in es: adj[u].add(v); adj[v].add(u)
        for v,ns in adj.items():
            if v==m-1 or len(ns)!=2 or m-1 in ns: continue
            a,b=sorted(ns)
            assert b-a in (1,m-2)
            n_wedges+=1
    assert max(2*r+4,r+5,6)==2*r+4
    assert max(r+6,9)==r+6
    assert 4*r-1>3*r+10
    print(f'r={r}, m={m}, finite donor wedges={n_wedges}, demand>capacity: {4*r-1}>{3*r+10}')
