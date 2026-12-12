from skew import *
from sys import argv
for n in range(2,int(argv[1])+1):
 bad=Counter();ct=0;ex={}
 for l,m in diagrams2(n,True):
  if l[0]<len(l):continue
  ct+=1
  c=counts(l,m,n)
  for k in range(2,n+1,2):
   diff=sum(v*(-1)**(n-len(q)) for q,v in c.items() if q[0]<k or (q[0]==k and (len(q)==1 or q[1]<k)))
   if diff<0:
    bad[k]+=1
    if k not in ex:ex[k]=(l,m,diff)
  if ct%200==0:counts.cache_clear()
 print(n,ct,bad,ex,flush=True)
