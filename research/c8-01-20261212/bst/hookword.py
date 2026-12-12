from canon import *
from itertools import product
@cache
def hookfam(w,m=50,top=True):
 if not w:return ((),)
 return tuple((i,)+x for i in range(1,min(m,len(w))+1) if ((tuple(sorted(w[1:i]))==w[1:i]) if top else len(set(w[:i]))==1) for x in hookfam(w[i:],i,False))
for n in range(2,15):
 bad=0;seen=set()
 p=parts(n)
 for w in product([0,1],repeat=n-1):
  f=hookfam((9,)+w)
  if f in seen:continue
  seen.add(f)
  for v in reversed(p):
   if sum(chi(v,m) for m in f)<0:
    if not bad:print('bad',w,v,f[:8])
    bad+=1;break
 print(n,len(seen),bad,flush=True)
