"""Exact progression and omission checks for a most-significant-digit DFA.

States absent from a row are encoded by -1. State 0 is initial and loops on 0.
"""
from collections import deque
from functools import cache

def check(rows, accepting, cap=20000, verbose_rays=False):
    b=len(rows[0]); n=len(rows); acc=set(accepting)
    assert rows[0][0]==0
    # q contains paths for 0 <= x <= y in equal-width padded expansions.
    # The high-prefix discrepancy 2Y - X - Z can only be -1, 0 or 1:
    # the unprocessed digits change the total by less than twice their place.
    triples=[(i,j,c,strict) for i in range(n) for j in range(n)
             for c in (-1,0,1) for strict in (False,True)]
    indices={p:i for i,p in enumerate(triples)}
    edges=[[0]*b for _ in triples]
    end=0
    for k,(i,j,c,strict) in enumerate(triples):
        if strict and c==0 and i in acc and j in acc:end|=1<<k
        for dx,nx in enumerate(rows[i]):
            if nx<0:continue
            for dy,ny in enumerate(rows[j]):
                if ny<0 or (not strict and dx>dy):continue
                t=b*c+2*dy-dx
                for dz in range(max(0,t-1),min(b-1,t+1)+1):
                    edges[k][dz]|=1<<indices[nx,ny,t-dz,strict or dx<dy]
    start=1<<indices[0,0,0,False]

    # Existential AP check first: tracking a single witness avoids a
    # determinization for candidates that already contain a progression.
    seen={(0,indices[0,0,0,False])}; pending=deque([(0,indices[0,0,0,False],0)])
    while pending:
        s,k,value=pending.popleft()
        for d,ns in enumerate(rows[s]):
            if ns<0:continue
            mask=edges[k][d]; nv=b*value+d
            if ns in acc and mask & end:return 'progression',nv
            while mask:
                v=mask & -mask;mask-=v; nk=v.bit_length()-1
                if (ns,nk) not in seen:
                    seen.add((ns,nk));pending.append((ns,nk,nv))
    @cache
    def step(mask,d):
        result=0
        while mask:
            v=mask & -mask;mask-=v
            result|=edges[v.bit_length()-1][d]
        return result
    def follow(key,d):
        s,v=key
        return rows[s][d] if s>=0 else -1,step(v,d)
    def is_hole(key):
        s,v=key
        return s not in acc and not v & end
    # A recurring uncovered canonical word family disproves finite omissions.
    initials=[follow((0,start),d) for d in range(1,b)]
    prefixes=initials+[follow(p,d) for p in initials for d in range(b)]
    for seed in prefixes:
        for word in [(d,) for d in range(b)]+[(0,b-1),(b-1,0)]:
            path=[];idx={};cur=seed
            while cur not in idx:
                idx[cur]=len(path);path.append(cur)
                for d in word:cur=follow(cur,d)
            if any(is_hole(k) for k in path[idx[cur]:]):
                return 'infinitely many omissions',len(path)
    if verbose_rays:
        from itertools import product
        from collections import deque as dq
        candidates=[(follow((0,start),d),(d,)) for d in range(1,b)]
        for first,word in candidates:
            if len(word)<3:
                candidates.extend((follow(first,d),word+(d,)) for d in range(b))
        for seed,prefix in candidates:
            for length in range(1,5):
                for cycle in product(range(b),repeat=length):
                    path=[];idx={};cur=seed
                    while cur not in idx:
                        idx[cur]=len(path);path.append(cur)
                        for d in cycle:cur=follow(cur,d)
                    after=idx[cur];period=len(path)-after
                    for k in range(after,len(path)):
                        done=set();front=dq([(path[k],())])
                        while front:
                            key,suffix=front.popleft()
                            if key in done:continue
                            done.add(key)
                            if is_hole(key):
                                return 'hole ray',(prefix,cycle,k,period,suffix)
                            if len(suffix)<6:
                                front.extend((follow(key,d),suffix+(d,)) for d in range(b))
    # The canonical positive encodings have a nonzero first digit.
    states=[]; ids={}; graph=[]; holes=set()
    def put(s,m):
        key=s,m
        if key not in ids:
            ids[key]=len(states);states.append(key)
        return ids[key]
    for d in range(1,b):put(rows[0][d],step(start,d))
    for idx,(s,mask) in enumerate(states):
        if s not in acc and not mask & end:holes.add(idx)
        if len(states)>cap:return 'state limit',len(states)
        graph.append({put(rows[s][d] if s>=0 else -1,step(mask,d)) for d in range(b)})
    pred=[set() for _ in graph]
    for i,row in enumerate(graph):
        for j in row:pred[j].add(i)
    useful=set(holes);waiting=deque(holes)
    while waiting:
        new=pred[waiting.popleft()]-useful
        useful|=new;waiting.extend(new)
    degree={s:len(pred[s]&useful) for s in useful}
    ready=deque(s for s in useful if degree[s]==0);num=0
    while ready:
        s=ready.popleft();num+=1
        for t in graph[s]&useful:
            degree[t]-=1
            if not degree[t]:ready.append(t)
    if num<len(useful):return 'infinitely many omissions',len(states)
    # Infinite selected set follows from finite omissions, since a finite
    # set can cover only finitely many integers.
    return 'finite omissions, three-free',len(states)

if __name__=='__main__':
    from explore import families
    from collections import Counter
    import sys
    b,m,n=map(int,sys.argv[1:]); stats=Counter(); results={}
    # Identify equivalent labelings by first occurrence in a breadth-first
    # scan. The quotient keeps one copy of every reachable rooted automaton.
    for tr,ac in families(b,m,n):
        seen=[0]; old={0}
        for s in seen:
            for dest in tr[s]:
                if dest>=0 and dest not in old:
                    seen.append(dest);old.add(dest)
        if seen!=list(range(n)):continue
        outcome,extra=check(tr,ac)
        stats[outcome]+=1
        if outcome not in ('progression','infinitely many omissions'):
            print(tr,ac,outcome,extra,flush=True)
    print((b,m,n),stats,flush=True)
