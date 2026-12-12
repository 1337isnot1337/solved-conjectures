import numpy as np
def power(A,x):
 D,U=np.linalg.eigh(A)
 return (U*(np.maximum(D,0)**x)[...,None,:])@U.swapaxes(-1,-2)
def gen(s,M=10000):
 rng=np.random.default_rng(273)
 J=np.exp(rng.uniform(-3,2,(M,2,3)))
 J[:,0,-1]*=2
 A=J@J.swapaxes(1,2);G=power(A,1/(s-1))
 c=G@J
 w=J**(s+1)/c**(s-1)
 return G,J,w
def gap(s,G,J,w,Z):
 c=Z@J/J
 f=(c**s*w).sum(axis=(1,2))
 return f/(np.maximum(0,np.linalg.eigvalsh(Z))**s).sum(axis=1)
if __name__=='__main__':
 for s in [2,2.5,3,3.001,3.2,4,5,7,12]:
  G,J,w=gen(s)
  rng=np.random.default_rng(34)
  K=rng.uniform(0,4,(len(G),2,2))
  Z=K@K.swapaxes(1,2)
  R=gap(s,G,J,w,Z)
  print(s,R.max(),(R>1.).sum())
  if R.max()>1.:
   i=R.argmax();print('G=',np.round(G[i],4).ravel(),'Z=',np.round(Z[i],4).ravel())
