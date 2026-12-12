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
for m in range(4,9,2):
 q=2**m;n=q+1
 seen=set()
 for e in range(2,n//2+1):
  if e in seen or gcd(e*(e+1)*(e-1),n)>1:continue
  seen.update([e,n-e,pow(e,-1,n),n-pow(e,-1,n)])
  W,nb,ts,vis=pack(m,e)
  def obs(t):
   X={v for v in W if ((v^t)|((v^t)>>m))&(q-1)==q-1}
   return sum(len(nb[v]&X) for v in X)//2%2
  def quick(x=0):
   for t in range(0,q):
    if obs(t+q*x):return t
   return -1
  f=quick()
  if m<=6 or f<0 or not any(v%2 for v in vis.values()):
   print(m,e,'ts',sum(v%2 for v in vis.values()),'obs',f,quick(q//2),quick(2),flush=True)
