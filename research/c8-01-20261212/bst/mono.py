from skew import *
for n in range(2,18):
 bad=0;bb=Counter();allp=0
 for l in parts(n):
  if l[0]<len(l):continue
  c=counts(l,(0,)*len(l),n)
  for q in list(c):
   for i in set(q)-{1}:
    j=q.index(i);w=q[:j]+q[j+1:]+(1,)*i
    allp+=1
    if c[w]<c[q]:
     if not bad:print('bad',l,q,c[q],w,c[w],flush=True)
     bad+=1;bb[i]+=1
  counts.cache_clear()
 print(n,allp,bad,bb,flush=True)
