from math import factorial as fac,prod
from fractions import Fraction as F
from skew import *
from functools import cache
@cache
def pl(q):
 n=sum(q)
 if not n:return F(1)
 c=0
 for l in parts(n):
  if l[0]<len(l):continue
  m=(0,)*len(l)
  u=1 if l==tuple(sum(y>i for y in l) for i in range(l[0])) else 2
  c+=u*chi(l,(1,)*n)*counts(l,m,max(q))[q]
 counts.cache_clear()
 return F(c,fac(n))
for q in [(2,)*k for k in range(1,6)]+[(3,),(3,2),(3,2,2),(3,3),(3,3,2),(4,),(4,2),(4,2,2),(4,3),(4,3,2),(4,4),(5,),(5,2),(6,)]:
 q=tuple(q);print(q,pl(q),float(pl(q)),flush=True)
