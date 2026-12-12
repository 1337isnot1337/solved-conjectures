from functools import cache
from verify_centroid_edge import rooted_shapes
from sympy import symbols, factor_list, Poly
a,b,t=symbols("a b t")
one=Poly(1,a,b,t)
x=Poly(t,a,b,t)
@cache
def uv(tree):
 u,v=one,x
 for c in tree:
  p,q=uv(c)
  u*=p*(1+a)+q*b
  v*=p*a+q*(1+b)
 return u,v
def name(t):return '('+''.join(map(name,t))+')'
def factors(tree):
 u,v=uv(tree)
 return [(str(f.as_expr()),k) for f,k in factor_list((u-v).exquo(one-x))[1]]
def check(n):
 import sys
 for m,trees in list(rooted_shapes(n).items())[1:]:
  bad=0
  for tree in trees:
   f=factors(tree)
   if sum(k for p,k in f)>1:
    bad+=1
    if bad<=6:print('split',name(tree),[p[:85] for p,k in f],flush=True)
  print(m,len(trees),bad,flush=True)
if __name__=='__main__':
 import sys
 check(int(sys.argv[1]))
