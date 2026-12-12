from core import *
from itertools import combinations
from collections import defaultdict
from math import log
import random
def shape(m,b):
 a=[v+i for i,v in enumerate(sorted(b))]
 c=D(m,a)(1+x); y=list(map(int,c));n=len(y)-1
 if min(y)<=0:
  print(a,[(i,t) for i,t in enumerate(y) if t<=0][:6],flush=True);raise SystemExit
 z=sum(y)
 dips=[(round(y[i]/z*n**.5,8),i) for i in range(max(1,n//2-int(n**.5*2.3)),n//2+1) if y[i-1]>y[i]<=y[i+1]]
 d=min((99.,0),*dips) if dips else (99.,0)
 return (d[0],a,d[1])
random.seed(1228)
for m in [6,8,10,12]:
 v=[]
 for add in [1,3,7,16,32]:
  for l in sorted({1,2,m//3,m//2,m-2,m-1,m}):
   v.append(shape(m,[0]*(m-l)+[add]*l))
   v.append(shape(m,[add]*(m-l)+[add*2]*l))
 for k in range(12):
  v.append(shape(m,[int(random.random()**2*random.randrange(2,32)) for i in range(m)]))
 print(m,sorted(v)[:4],flush=True)
