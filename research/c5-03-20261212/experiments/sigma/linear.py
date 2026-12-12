from sympy import primerange,factorint
from functools import cache
def linear(p):
 return [q for q in factorint(p+1) if q>=5]
@cache
def down(p):
 lo=set()
 for q in linear(p):lo.update(down(q));lo.add(q)
 return lo
edges=roots=tests=0
for p in primerange(5,100000):
 for q in factorint(p*p+p+1):
  if q<p:continue
  edges+=1
  assert p not in down(q),(p,q)
  tests+=len(down(q))
  if (q*q+q+1)%p==0: print('mutual',p,q)
  if q%3==1 and q-1-p>p and all((q-1-p)%i for i in range(2,int((q-1-p)**.5)+1)):
   roots+=1;assert p%3!=(q-1-p)%3
print('arcs and smaller reachable ordered pairs; both prime roots',edges,tests,roots)
