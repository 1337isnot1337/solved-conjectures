"""Look for closed components with no common leaf, with explicit caps."""
from collections import deque
from itertools import combinations
from random import Random
from test_common_leaf_exchange import moves,profile

def random_packing(n,rng):
    universe=set(combinations(range(n),2))
    while True:
        resid=universe.copy()
        out=[]
        for k in range(n,1,-1):
            seed=rng.randrange(n)
            verts={seed};es=set()
            while len(verts)<k:
                cand=sorted(e for e in resid if (e[0] in verts)!=(e[1] in verts))
                if not cand:break
                e=rng.choice(cand);es.add(e);verts.update(e)
            if len(verts)!=k:break
            out.append(tuple(sorted(es)));resid-=es
        else:return tuple(out)

def traverse(seed,n,cap):
    seen={seed}
    todo=deque([(seed,0)])
    while todo:
        P,i=todo.popleft()
        if min(profile(P,n))==0:
            return 'success',i,len(seen)
        for Q in moves(P):
            if Q not in seen:
                seen.add(Q);todo.append((Q,i+1))
                if len(seen)>cap:return 'cap',i+1,len(seen)
    return 'closed',0,len(seen)

if __name__=='__main__':
    rng=Random(743120)
    for n in (7,8,9):
        counts={};worst=0
        for j in range(80):
            seed=random_packing(n,rng)
            tag,dist,size=traverse(seed,n,2000)
            counts[tag]=counts.get(tag,0)+1
            if tag=='success':worst=max(worst,dist)
            if tag=='closed':
                print('closed witness',n,j,seed,size,flush=True)
                break
        print(n,counts,'max witnessed distance',worst,flush=True)
