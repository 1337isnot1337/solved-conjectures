from itertools import combinations,product
from collections import deque
digits=tuple(combinations(range(4),2))
def steps(c,a,b,d):
 return {4*c+2*y-x-d for x in a for y in b if abs(4*c+2*y-x-d)<=1}
for t in digits:
 good=[]
 for a,b,c in product(digits,digits,(-1,1)):
    reachable={c}
    while True:
     more=reachable.union(*(steps(q,a,b,d) for q in reachable for d in t))
     if more==reachable:break
     reachable=more
    if 0 not in reachable:good.append((a,b,c))
 init=frozenset(good);stack=deque([(init,'')]);seen={init};best=1000
 while stack:
    cells,s=stack.popleft()
    if len(cells)<best:best=len(cells);word=s;rem=cells
    for d in t:
     nxt=frozenset((a,b,j) for a,b,c in cells for j in steps(c,a,b,d))
     if nxt not in seen:stack.append((nxt,s+str(d)));seen.add(nxt)
 print('target',t,'initial',len(init),'min',best,'word',word,'rem',sorted(rem),flush=True)
