from check import partitions
from tall import removals
from functools import cache
from math import factorial
from fractions import Fraction
from collections import Counter
import sys
@cache
def paths(l,der=0):
 if not l:return {():(1,1)}
 out={}
 for j,s in removals(l):
  if j<=der:continue
  h=sum(a!=b for a,b in zip(l,s+(0,)*(len(l)-len(s))))-1
  for q,(b,c) in paths(s,der).items():
   if not q or q[-1]>=j:
    key=q+(j,)
    z,t=out.get(key,(0,0))
    out[key]=(z+b,t+(-1)**h*c)
 return out
def conj(l):return tuple(sum(i>k for i in l) for k in range(l[0]))
def base(n):
 import numpy as np
 P=list(partitions(n,n));Q=[p for p in P if p>=conj(p)]
 print(n,len(P),len(Q),flush=True)
 R=[paths(l) for l in P]
 X=np.array([[c.get(q,(0,0))[1] for q in P] for c in R],dtype='int64')
 B=np.array([[paths(l).get(q,(0,0))[0] for q in P] for l in Q],dtype='int64')
 mx=max(sum(int(x)**2 for x in r) for r in B)
 f=[int(r[-1]) for r in X];g=[int(r[-1]) for r in B]
 print(mx,2**63,sum(b*b for b in f)==factorial(n),flush=True)
 if mx>=2**63:raise OverflowError(mx)
 Y=B@X.T.copy(order='F')
 m,u,v=min((Fraction(int(x),g[i]*f[j]),i,j) for i,row in enumerate(Y) for j,x in enumerate(row))
 print('min',m,float(m),Q[u],P[v])
 for k in range(0,10):
  L=[(Fraction(int(x),g[i]*f[j]),i,j) for i,row in enumerate(Y) for j,x in enumerate(row) if n-min(Q[i][0],max(P[j][0],len(P[j])))==k]
  if L:
   m,u,v=min(L);print('def',k,m,float(m),Q[u],P[v])
 for k in range(0,17):
  z=[(sum(b for p,(b,t) in R[i].items() if p[-1]>1)/f[i],l) for i,l in enumerate(P) if n-l[0]==k and l>=conj(l)]
  if z:print('der',k,max(z))
if __name__=='__main__':base(int(sys.argv[1]))
