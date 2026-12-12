from random import Random
from itertools import combinations
from collections import Counter

def all_covers(n,edges):
 # Encode selected subgraph by non-tree edges. Use Kruskal forest.
 nbs=[0]*n;un=[{i} for i in range(n)]
 trees=[[] for _ in range(n)];cycles=[]
 def link(i,j):return (1 << i)+(1<<j)
 for u,v in edges:
  nbs[u]|=1<<v;nbs[v]|=1<<u
  if v not in un[u]:
   both=un[u]|un[v]
   for w in both:un[w]=both
   trees[u].append(v);trees[v].append(u)
  else:
   def path(w,p):
    if w==v:return []
    for y in trees[w]:
     if y==p:continue
     rem=path(y,w)
     if rem is not None:return [(w,y)]+rem
   cycles.append(path(u,-1)+[(u,v)])
 xy=[link(u,v) for u,v in edges]
 def encode(c):return sum(1<<xy.index(link(*e)) for e in c)
 cy=[encode(c) for c in cycles]
 assert len(un[0])==n and all(y.bit_count()==3 for y in nbs)
 bridges=len([i for i in range(len(edges)) if not any(y>>i&1 for y in cy)])
 if bridges:return None
 msk=(1<<n)-1
 good=[];x=0;mc=0
 for k in range(1,1<<len(cy)):
  x^=cy[(k&-k).bit_length()-1]
  z=x;sel=0
  while z:
   sel|=xy[(z&-z).bit_length()-1]
   z&=z-1
  z=sel
  while z:
   if (sel&nbs[(z&-z).bit_length()-1]).bit_count()!=2:break
   z&=z-1
  if not z:
   good.append(sel);mc=max(mc,sel.bit_count())
 def check(x):
  u=msk^x
  while u:
   z=u&-u
   a=0;d=0
   while z:
    j=z&-z;z^=j
    a+=1;u^=j;adj=nbs[j.bit_length()-1]
    d+=(adj&(msk^x)).bit_count()
    z|=adj&u
   if d>2*a:return False
  return True
 pair=any(check(x) for x in good)
 return mc,pair,len(good)

def gen(n,rng):
 while 1:
  ps=list(range(n));rng.shuffle(ps)
  if all(abs(u-v) not in (1,n-1) for u,v in zip(ps[::2],ps[1::2])):break
 return [(j,(j+1)%n) for j in range(n)]+list(zip(ps[::2],ps[1::2]))

if __name__=="__main__":
 rng=Random(933)
 for n in range(6,24,2):
  st=Counter(); ex=None
  for j in range(70):
   e=gen(n,rng);r=all_covers(n,e)
   st[r[1]]+=1
   if not r[1] and not ex:ex=(e[n:],r)
  print(n,st,ex,flush=True)
