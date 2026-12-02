from itertools import combinations
from collections import deque,Counter
from functools import cache
def test(b,D):
    @cache
    def step(p,d):
        c,s=p
        return frozenset((b*c+2*y-x-d,s or x<y) for x in D for y in D
                if (s or x<=y) and abs(b*c+2*y-x-d)<=1)
    # If the target has a neighboring selected sibling, strict high covers
    # of that sibling are forbidden. Check each available choice separately.
    conditions=[(False,False)]
    if any(d+1 in D for d in D):conditions.extend([(True,False),(False,True)])
    for lo,hi in conditions:
        P={(c,s) for c in (-1,0,1) for s in (False,True) if not (s and (c==0 or lo and c==-1 or hi and c==1))}
        while True:
            Q={p for p in P if all(step(p,d)<=P for d in ())} if False else {p for p in P if all(not (q==(0,True)) for d in D for q in step(p,d))}
            if Q==P:break
            P=Q
        # Only time zero has the chosen neighbor properties; at every stage
        # paths creating a strict AP of selected extensions are impossible.
        allowed={(c,s) for c in (-1,0,1) for s in (False,True) if (c,s)!=(0,True)}
        while True:
            nxt={p for p in allowed if all(step(p,d)<=allowed for d in D)}
            if nxt==allowed:break
            allowed=nxt
        start=frozenset(P & allowed),True
        queue=deque([(start,())]);seen={start}
        while queue:
            (lanes,live),w=queue.popleft()
            if not live and (0,True) not in lanes:return (lo,hi),w
            for d in range(b):
                new=frozenset(t for p in lanes for t in step(p,d)),live and d in D
                if new not in seen:seen.add(new);queue.append((new,w+(d,)))
    return None
def masks(b):
    # Enumerate only cyclic three-free sets through an incremental test.
    def gen(ds,start):
        if len(ds)**2>b and len({(2*y-x)%b for x in ds for y in ds})==b:yield ds
        for d in range(start,b):
            if any((2*x-d)%b in ds or (2*d-x)%b in ds or (2*x-d)%b==d for x in ds):continue
            yield from gen(ds+(d,),d+1)
    yield from gen((),0)
if __name__=='__main__':
 import sys
 for b in map(int,sys.argv[1:]):
    surviving=[]
    for D in masks(b):
        if test(b,D) is None:surviving.append(D)
    print('base',b,'survive',len(surviving),'size counts',Counter(map(len,surviving)),'sample',surviving[:3],flush=True)
