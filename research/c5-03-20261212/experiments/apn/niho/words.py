from math import gcd
from collections import Counter
def pack(m,e):
 q=2**m;n=q+1
 perm=[((i+1)*e%n)-1 for i in range(q)]
 W=[i+q*perm[i] for i in range(q)]
 S=set(W)
 def nooverlap(u,v):return ((u^v)|((u^v)>>m))&(q-1)==q-1
 nb={v:set(u for u in W if nooverlap(u,v)) for v in W}
 triples=[];vis=Counter()
 for i,v in enumerate(W):
  for w in nb[v]:
   if w<=v:continue
   for x in nb[v]&nb[w]:
    if x<=w:continue
    y=x^v^w
    assert y in S
    if y<=x:continue
    vis.update([v,w,x,y]);triples.append((v,w,x,y))
 return W,nb,triples,vis
def dec(v):
 return format(v,'0%db'%(2*m))
for m in range(4,11,2):
 n=2**m+1;seen=set()
 for e in range(2,n):
  if e in seen or gcd(e*(e+1)*(e-1),n)>1:continue
  seen.update([e,n-e,pow(e,-1,n),n-pow(e,-1,n)])
  W,nb,ts,vis=pack(m,e)
  print(m,e,'deg',min(map(len,nb.values())),max(map(len,nb.values())),len(ts),'odd',sum(c%2 for c in vis.values()),'zero',len(W)-len(vis),'0',vis[W[0]],'k',len(set(vis.values())),flush=True)
