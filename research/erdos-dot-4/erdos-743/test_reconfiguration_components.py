"""Exact quotient of K_m packing reconfiguration by global relabeling."""
from collections import defaultdict,deque
from itertools import permutations,combinations
from functools import cache
from test_full_donor_stars import packings
from test_common_leaf_exchange import normalize, moves, profile

def audit(n):
    def relabel(edges,p):
        return tuple(sorted((min(p[a],p[b]),max(p[a],p[b])) for a,b in edges))
    perms=list(permutations(range(n)))
    @cache
    def top_maps(es):
        goal=min(relabel(es,p) for p in perms)
        return tuple(p for p in perms if relabel(es,p)==goal)
    @cache
    def canon(p):
        return min(tuple(relabel(es,r) for es in p) for r in top_maps(p[0]))
    states={canon(normalize(p)) for p in packings(n)}
    left=set(states);components=0;bad=[];worst_good_distance=0;max_size=0
    while left:
        seed=min(left); members={seed};todo=deque([seed]);adj={}
        while todo:
            p=todo.popleft()
            adj[p]={canon(q) for q in moves(p)}
            assert adj[p]<=states
            for q in adj[p]-members:
                members.add(q);todo.append(q)
        left-=members;components+=1;max_size=max(max_size,len(members))
        dist={p:0 for p in members if min(profile(p,n))==0}
        if not dist:
            bad.append((seed,len(members)))
        else:
            todo=deque(dist.keys())
            while todo:
                p=todo.popleft()
                for q in adj[p]-dist.keys():
                    dist[q]=dist[p]+1;todo.append(q)
            assert dist.keys()==members
            worst_good_distance=max(worst_good_distance,max(dist.values()))
    print(n,'relabeling classes',len(states),'components',components,'max component',max_size,
          'components with no common leaf',len(bad),'max distance in good ones',worst_good_distance,flush=True)
    return bad
if __name__=='__main__':
    for n in (4,5,6):
        for P,k in audit(n)[:5]: print('closed negative example',P,k)
