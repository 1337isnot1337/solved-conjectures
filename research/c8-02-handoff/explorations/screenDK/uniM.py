import numpy as np,itertools as it,math
rng=np.random.default_rng(395)
def check(n,m,A,y):
 R=1/(1+y);W=y*R; b=1/(1+A@y)
 dims=3+A.sum(1)
 if math.prod(dims)>400000:return
 rows=np.array(list(it.product([0,1],repeat=n)))
 N=(rows@A)>0
 T=np.prod(np.where(N,R,1),axis=1)
 Z=np.zeros(dims);M=np.zeros(dims)
 Z[tuple(rows.T)]=T;M[tuple(rows.T)]=T*(rows.sum(1)-N@W)
 for j in range(-n,m):
  z=Z.copy();t=M.copy()
  for i in ([j+n] if j<0 else np.flatnonzero(A[:,j])):
   l=[slice(None)]*n;l[i]=slice(1,None)
   r=l.copy();r[i]=slice(None,-1)
   l=tuple(l);r=tuple(r)
   z[l]+=Z[r]*(b[i] if j<0 else R[j])
   t[l]+=(M[r]-Z[r])*b[i] if j<0 else (M[r]+Z[r]*W[j])*R[j]
  Z=z;M=t
 rat=M/np.maximum(1e-150,Z);mn=rat.min()
 if mn<-1e-8:
  print(A,y,mn,np.unravel_index(np.argmin(rat),rat.shape),flush=True);return True
for i in range(2000):
 n=int(rng.integers(1,6));m=int(rng.integers(2,10))
 A=(rng.random((n,m))<rng.uniform(.22,.99)).astype(int)
 if check(n,m,A,np.exp(rng.uniform(-5,6,m))):break
else:print('none',flush=True)
