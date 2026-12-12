from itertools import combinations,product
from math import comb
import numpy as np,scipy.optimize as so
def allmatch(V):
 if not V:yield ();return
 x,*Y=V
 yield from allmatch(Y)
 for y in Y:
  for p in allmatch([z for z in Y if z!=y]):
   yield (2**x+2**y,)+p
def info(p):
 A,B=14,112;d=len(p);v=sum(p)
 a,b=map(lambda x:sum((x&e)==e for e in p),(A,B))
 r,s=map(lambda x:sum((x&e)>0 and e&1 for e in p),(A,B))
 k=d-a-b-r-s
 def closed(u):return int(v&u==u and all(e&u in [0,e] for e in p))
 x=closed(15);y=closed(113);z=closed(126)
 def w(X,g):
  if any((e&X)not in (0,e)for e in p):return 0
  return comb(1+d,g)
 return (1,r,s,a,b,k,x,y,z,(1+d)*int(not v&1),w(A,a),w(B,b),comb(1+d,3))
V=np.array(sorted({info(p) for p in allmatch(list(range(7)))}))
def extremal(c,f):
 b=np.array([15,3,3,3,3,9,*c])
 r=so.linprog(V[:,9:]@f,A_eq=V[:,:9].T,b_eq=b,method='highs',options={'threads':1})
 assert r.success
 return r.fun,r.eqlin.marginals
if __name__=='__main__':
 for c in product(range(2),repeat=3):
  m,u=extremal(c,np.ones(4));n,v=extremal(c,-np.ones(4))
  print(c,m,-n,u.round(3),-v.round(3))

