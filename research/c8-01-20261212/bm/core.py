from flint import fmpz_poly as P, fmpz_poly, fmpq_poly as Q
from functools import lru_cache
from math import comb
x=P([0,1])
@lru_cache(None)
def B(n):return P([comb(n+k,k)*comb(2*(n-k),n-k) for k in range(n+1)])
def det(M):
 a=[r[:] for r in M]
 d=P([1])
 for k in range(len(a)-1):
  for i in range(k+1,len(a)):
   for j in range(k+1,len(a)):
    a[i][j]=(a[i][j]*a[k][k]-a[i][k]*a[k][j])//d
  d=a[k][k]
 return a[-1][-1]
def D(m,a=0):
 A=[a+i for i in range(m)] if type(a)==int else a
 return det([[B(i+j) for j in range(m)] for i in A])
if __name__=='__main__':
 import numpy as np
 for m in range(2,12):
  d=D(m)
  if m<6:print(m,d.factor())
  for a in (0,1,5):
   e=D(m,a)
   roots=np.roots([float(t) for t in e][::-1])
   print((m,a),'maxreal',round(max(roots.real),4),'maxr',round(max(abs(roots-1)),4),'min',round(min(roots.real),4), 'maxadj',max(roots,key=lambda z:z.real))
