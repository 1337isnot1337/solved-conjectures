from itertools import combinations
from random import Random
def D(S):
 return {tuple(sorted((a^b,a^c,b^c))) for a,b,c in combinations(S,3)}
def C(S,h):
 return sorted({a if a<h or (a^h) in S else a^h for a in S})
r=Random(564)
for m in [4,5,6,7]:
 ct=0
 for n in range(6,min(24,1<<m)):
  found=False
  for i in range(2500 if m<7 else 500):
   h=1<<(m-1)
   S=set(r.sample(range(1<<m),n))
   s=C(S,h)
   d0,d1=len(D(S)),len(D(s))
   if d0<d1:
    print(m,n,S,d0,d1,flush=True);found=True;break
  if found: break
 else: print(m,"no increase",flush=True)
