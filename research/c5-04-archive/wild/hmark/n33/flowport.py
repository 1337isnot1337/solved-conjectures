from fractions import Fraction as F
from math import comb,prod
from collections import defaultdict,Counter
from functools import cache
from itertools import combinations_with_replacement
@cache
def branches(state):
 # pattern of marked ports in up to 3 components
 def branch(u,offset,left,ord):
  if not left:
   yield ((),1)
   return
  for j in range(offset,len(u)):
   v=u[j]
   if j!=offset and v==u[j-1]:continue
   for b in range(1,min(v,left,ord if j and v==u[j-1]else 3)+1):
    for T,a in branch(u,j+1,left-b,b):
     yield (((v,b),)+T,a)
 R=[]
 for pattern,_ in branch(state,0,3,3):
  v=list(state)
  w=1
  size=-3
  for i,(n,m)in enumerate(pattern):
   c=v.count(n)
   v.remove(n);size+=n
   w*=c*comb(n,m)
  for p in Counter(pattern).values():w//=2 if p==2 else 6 if p==3 else 1
  dest=tuple(sorted(v+[size])) if size else ()
  R.append((pattern,dest,w))
 assert sum(x[2]for x in R)==comb(sum(state),3)
 return R
def load(n):
 e={n:{(1,)+(2,)*((n-1)//2):F(n)}}
 for m in range(n,6,-3):
  d=defaultdict(F)
  for state,p in e[m].items():
   for T,y,r in branches(state):
    if y:d[y]+=r*p/comb(m,3)
  e[m-3]=d
 return e
def ways(state,k):
 rows=[1]+[0]*k
 for n in state:
  for j in range(k,n-1,-1):rows[j]+=rows[j-n]
 return rows[-1]
if __name__=='__main__':
 for n in (33,15):
  for m,d in load(n).items():
   print(m,len(d),round(float(sum(d.values())),5),sum(len(branches(state))for state in d),flush=True)
   if m!=9:continue
   for s in d:
    print(''.join(map(str,s)),ways(s,3),round(float(d[s]),6),round(float(d[s])*ways(s,3),5))

