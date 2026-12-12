from math import factorial as fac,prod
from fractions import Fraction as F
from skew import *
from functools import cache
@cache
def z(beta):
 return prod(k**c*fac(c) for k,c in Counter(beta).items())
@cache
def coeff(pi):
 n=sum(pi); out=Counter()
 for l in parts(n):
  b=counts(l,(0,)*len(l),max(pi))[pi]
  if not b:continue
  for q in parts(n):
   out[q]+=chi(l,q)*b
 return {tuple(k for k in q if k>1):F(v,z(q)) for q,v in out.items() if v}
def show(p):return ' '.join(f'{f:+}p{".".join(map(str,q))}' for q,f in sorted(p.items()) if f)
def diff(w):return {q:sum(u.get(q,0)*c for c,u in w) for q in set().union(*(set(p) for _,p in w))}
if __name__=='__main__':
 for q in [(2,2),(2,2,2),(3,),(3,2),(3,3),(4,),(4,2),(4,3),(4,4),(5,),(5,2),(6,)]:
  print(q,show(coeff(q)))
