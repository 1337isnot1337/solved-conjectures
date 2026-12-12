import numpy as np
from rigid import *
import json
def optimize(n,E,b=100,steps=1200,seed=1):
 V=3*n
 rng=np.random.default_rng(seed)
 A=np.zeros((V,V,V))
 for e in E:
  for t in permutations(e):A[t]=.5
 X=rng.exponential(1.,(b,V))
 X[1:b//2]*=rng.binomial(1,.65,(b//2-1,V))
 X[:,0]+=1e-10
 X[0,:]=1
 X*=3/X.sum(axis=1)[:,None]
 for i in range(steps):
  g=np.einsum('ai,aij->aj',X,(X@A.reshape(V,V*V)).reshape(b,V,V))
  Y=X*g
  z=Y.sum(axis=1)
  X=Y*(3/np.maximum(z,1e-20))[:,None]
 k=np.argmax(z)
 return z[k]/3,X[k]
if __name__=='__main__':
 data=json.load(open('rowsok'))
 C=Counter()
 for d in data:
  D=record(d)
  key=tuple(sorted(typ(D)))
  if C[key]>3: continue
  E=graph(3,D)
  val,x=optimize(3,E,b=50,steps=900)
  print(key,d,'%.10f'%val,' '.join("%.4f"%z for z in x) if val>1+1e-10 else '',flush=True)
  C[key]+=1
