from pot import *
from collections import Counter
C=Counter();D=Counter();P={}
for n,m,t,H in cases11():
 s=10*n+9*m+7-42*t
 ds=de(H)
 C[s,n,m,t,min(ds.values()),max(ds.values()),twin(H)]+=1
 if s<5 and min(ds.values())==1:
  D[s,tuple(sorted(d for d in ds.values() if d<2)),max(ds.values())]+=1
  P.setdefault((s,n,m,t,twin(H)),H)
print([(v,c) for v,c in sorted(C.items()) if v[0]<=4])
print(D)
for v,H in sorted(P.items()):
 print(v,' '.join('.'.join(map(str,sorted(e))) for e in H))
