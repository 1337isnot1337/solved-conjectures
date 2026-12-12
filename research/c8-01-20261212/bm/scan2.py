from core import *
import numpy as np
for m in (3,4,5,6,8,10,12):
 for a in [1,4,16,48,120]:
  d=D(m,a)(1+x)
  e=[int(i) for i in d]
  k=d.degree(); av=k/2;s=k**.5
  norms=[round(v/sum(e)*s,7) for v in e]
  dips=[(round((i-av)/s,3),norms[i]) for i in range(1,k) if e[i-1]>e[i]<=e[i+1]]
  print(m,a,min(e)>0,dips[:4],flush=True)
  if min(e)<0:exit()
