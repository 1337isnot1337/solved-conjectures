from pc0 import *
from fractions import Fraction as F
def wt(l):return F(3,17+3*l)
budget={}
for ix,line in enumerate(open('rootsq')):
 if ix not in [50,103,110,145,165]:continue
 n,k,*a=map(int,line.split()); Q=list(zip(a[n::2],a[n+1::2]));a=a[:n]
 deg=collections.Counter(itertools.chain.from_iterable(Q))
 D=[x for x in deg if deg[x]==5]
 C=[j for j,(x,y)in enumerate(Q)if x in D and y in D]
 L=[loss(a,x,y)for x,y in Q]
 def go(start,W):
  if W<=2:return
  delta=(W-2)/sum(wt(L[j])for j in C)
  for x in D:
   profile=tuple(sorted(L[j]for j,e in enumerate(Q)if x in e))
   for j in C:
    if x in Q[j]:budget[profile,L[j]]=max(budget.get((profile,L[j]),0),delta)
  for j in range(start,k):
   l=L[j]
   if l<9:
    L[j]+=1;go(j,W-wt(l)+wt(l+1));L[j]-=1
 go(0,sum(map(wt,L)))
for P in sorted(set(x for x,y in budget)):
 costs=[budget.get((P,i),0)for i in P]
 print(P,round(float(sum(costs)),6),[round(float(x),5)for x in costs])
