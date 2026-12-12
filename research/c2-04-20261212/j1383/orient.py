from h2 import good
from itertools import combinations,product
def full(p,z):
 n=len(p)
 d={(x,y) if v==1 else (y,x) for (x,y),v in zip([(x,y)for x,y in combinations(range(n),2) if p[x]!=p[y]],z) if v}
 E=set()
 for i,j,k in combinations(range(n),3):
  t=(i,j,k)
  c=[p[x] for x in t]
  if len(set(c))==2:
   a=next(x for x in t if c.count(p[x])==1)
   if sum((a,y)in d for y in t)==1:E.add(t)
  if len(set(c))==3:
   L=[sum((a,y)in d for y in t)for a in t]
   if sorted(L) in ([0,0,0],[0,0,2],[1,1,1]):E.add(t)
 return d,E
def core(T):
 p=(0,1,2)+T
 for z in product((0,1,-1),repeat=sum(x!=y for x,y in combinations(T,2))):
  d,E=full(p,(0,)*(3+2*len(T))+z)
  if good(len(p),E):yield {(a-3,b-3) for a,b in d},E
if __name__=='__main__':
 for t in [(0,1,2,2),(0,1,2,0,1)]:
  for d,e in core(t):
   if {(0,1),(1,2),(2,0)}<=d and (0,3) in d:print(t,sorted(d))
