from math import gcd,prod
from itertools import product
from fractions import Fraction
from collections import defaultdict
def factor(n):
 d=2;f={}
 while d*d<=n:
  while n%d==0:f[d]=f.get(d,0)+1;n//=d
  d+=1
 if n>1:f[n]=1
 return f
Q=32
vals=defaultdict(list)
for u in range(1,Q+1):
 f=factor(u)
 for ex in product(range(21),repeat=len(f)):
  prof=dict(zip(f,ex));fac=prod(Fraction(b+2*a+1,b+1) for (p,a),b in zip(f.items(),ex))
  vals[u*u/fac].append((u,prof))
for val,v1 in vals.items():
 for u,U in v1:
  for v,V in vals.get(2*val,[]):
   if gcd(u,v)==1:print(u,U,v,V)
