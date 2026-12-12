from g42 import *
from itertools import islice
D=Counter()
examples={}
def leafpattern(H):
 d=degree(H)
 return tuple(sorted(tuple(sorted(d[t] for t in bits(e^x)))for x in d if d[x]==1 for e in H if x&e))
for a,A in [('T',g) for g in TENS]+list(parts()):
 for b,B in [(t,H)for t,H in [('T',TENS[0]),('S',SINGLE)]]:
  for (i,U),(j,V) in [((a,A),(b,B)),((b,B),(a,A))]:
   if i=='Z' or (i==j=='S'):continue
   for f,G in [('X',first(U,V)),('Z',first(U,V,split=True)),('Y',second(U,V))]:
    for K in islice(G,10):
     key=(i,j,f,leafpattern(K))
     D[key]+=1; examples[key]=K
  covers.cache_clear()
for k in sorted(D): print(k,D[k])
