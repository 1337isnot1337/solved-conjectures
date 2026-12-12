import gzip,json,importlib
from math import comb,sqrt
import numpy as np
def export(n,h):
 mod=importlib.import_module("full19" if n==19 else f'n{n}')
 if n==19:
  value,sy,g=mod.solve(h)
  eq=sy.z[:len(sy.eq)-1];ge=sy.z[len(sy.eq):len(sy.eq)+len(sy.ge)-len(sy.w)]
 else:
  mod.RHO=.22
  value,score,sy,g=mod.evaldual(('mix',),h)
  eq=sy.z[:len(sy.eq)];ge=sy.z[len(sy.eq):len(sy.eq)+len(sy.ge)-1]
 den=10**14
 def vectors(Q):
  V,P=np.linalg.eigh((Q+Q.T)/2)
  X=(P*np.sqrt(np.maximum(0,V))).T
  return [[round(float(y)*den) for y in x]for x in X if np.max(abs(x)*den)>.49]
 def mul(v):return round(float(v)*den)
 psd=[]
 for (k,r,kind),Q in sy.dual.items():
  j=k-3 if kind=='edge'else k
  s=mod.sub(j,r)
  cols=([0]if not r else [])+s*(2 if kind=='inside'else 1)
  if n==19 and kind=='outside'and not r:cols+=[0]*((n-j)//3)
  D=np.array([sqrt(comb(a,r)*comb(j-r,r)/comb(j-a,r))for a in cols])
  Q=Q*D[:,None]*D[None,:]
  if n!=19 and kind=='outside'and not r:
   A=np.hstack([np.eye(len(Q)),-g[k].anchor])
   Q=A.T@Q@A
  psd.append([k,r,kind,vectors(Q)])
 data={'scale':den,'equal':list(map(mul,eq)),'upper':[max(0,mul(y))for y in ge],'squares':psd}
 print(n,len(eq),len(ge),len(psd),flush=True)
 with open(f'uniform/prices{n}.json.gz','wb')as f:f.write(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
for n,h in [(19,16),(25,19),(31,19)]:export(n,h)

