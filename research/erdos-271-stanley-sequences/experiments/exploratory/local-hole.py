from itertools import combinations,product
from collections import deque
from functools import cache
masks=tuple(combinations(range(4),2))
@cache
def edges(st,d):
 a,b,c,strict=st
 return frozenset((a,b,4*c+2*y-x-d,strict or x<y) for x in a for y in b
      if (strict or x<=y) and abs(4*c+2*y-x-d)<=1)
def hole(alphas,t):
 states={(a,b,c,True) for a,b,c in product(alphas,alphas,range(-1,2))}
 states.update((t,t,c,False) for c in range(-1,2))
 allow={p for p in states if not (p[2]==0 and p[3])}
 while True:
    ok={p for p in allow if all(edges(p,d)<=allow for d in t)}
    if ok==allow:break
    allow=ok
 start=(frozenset(allow),True);q=deque([(start,())]);seen={start}
 while q:
    (ss,live),w=q.popleft()
    if not live and not any(c==0 and s for a,b,c,s in ss):return ''.join(map(str,w)),len(seen)
    for d in range(4):
       nxt=frozenset(j for p in ss for j in edges(p,d)),live and d in t
       if nxt not in seen:
          seen.add(nxt);q.append((nxt,w+(d,)))
 return None,len(seen)
if __name__=='__main__':
 for family in (masks, tuple(p for p in masks if (p[1]-p[0])%2),((0,2),(1,3))):
    print('family',family)
    for t in family:print(t,hole(family,t))
