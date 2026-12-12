import check_edge_rejoining as e
from functools import cache
from collections import Counter
from verify_centroid import forest_polynomial
from verify_centroid_edge import edges_at_root
from itertools import product
from math import prod
@cache
def uv(tree,a,b,t):
 u,v=1,t
 for c in tree:
  p,q=uv(c,a,b,t)
  u*=p*(1+a)+q*b
  v*=p*a+q*(1+b)
 return u,v
def val(tree,a,b,t):
 u,v=uv(tree,a,b,t);return a*u+b*v
def compact(t):return '('+''.join(compact(x) for x in t)+')'
def evaluate(a,b,c,d):
 T=e.join(a,d);V=e.join(b,c)
 print([compact(x) for x in [a,b,c,d,T,V]])
 print(e.unmarked(a),e.unmarked(c))
 for ev in ((1,1,2),(1,2,3),(2,4,5),(5,4,3)):
  print(ev,val(T,*ev)-val(V,*ev))
 def U(t):return forest_polynomial(range(e.order(t)),edges_at_root(t))
 UT=U(T);UV=U(V)
 print(sorted((p,UT[p],UV[p]) for p in set(UT)|set(UV) if UT[p]!=UV[p])[-6:])
a=((), ((((), ((),)),),))
b=((((), ((((),),),)),),)
c=(((),), (((), ((),)),))
d=((((),), ((((),),),)),)
evaluate(a,b,c,d)
