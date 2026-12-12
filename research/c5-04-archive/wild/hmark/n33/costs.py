from frame import *
from check_blocker_catalog import decode_pivot
from itertools import accumulate
from collections import defaultdict
import pickle
def data():
 triples=[x for x in range(512)if x.bit_count()==3]
 pairs=[x for x in range(512)if x.bit_count()==2]
 pts=[1<<i for i in range(9)]
 costs=defaultdict(set)
 def water(v):
  v=list(v)
  while True:
   yield sum(comb(y,2)for y in v)
   for _ in range(3):v[v.index(min(v))]+=1
 for line in open('covers'):
  k,g,p=map(int,line.split())
  fa=set(decode_pivot(g,p))
  deg=[sum(x & i==i for x in fa)for i in pts]
  pair=[sum(x & i==i for x in fa)for i in pairs]
  m=sum(comb(x,2)for x in pair)
  v=sum(x*x for x in deg)-k*k
  r=v-(840-28*k+2*m)
  aa=sorted(30-2*sum(not(x&y)for y in fa)for x in triples if x not in fa)
  bb=sorted(sum((x&y).bit_count()==2 for y in fa)for x in triples if x not in fa)
  for j,(d,ms,u,w)in enumerate(zip(water(deg),water(pair),accumulate(aa,initial=0),accumulate(bb,initial=0))):
   b=k+j
   if b>42:break
   rr=max(0,r+u-2*(j*j//4 if k==28 else comb(j,2)))
   mm=max(ms,m+w)
   dd=2*d+3*b-b*b
   if not(j==0 and k==40 and r==0):
    if b!=28 and b!=42:rr=max(rr,10)
    costs[b].add((rr,mm,dd))
 result={}
 for b,v in costs.items():
  nm=[p for p in v if not any(z!=p and all(x<=y for x,y in zip(z,p))for z in v)]
  print(b,len(v),len(nm),sorted(nm)[:8])
  result[b]=nm
 pickle.dump(result,open('costs.pkl','wb'))
if __name__=='__main__':data()
