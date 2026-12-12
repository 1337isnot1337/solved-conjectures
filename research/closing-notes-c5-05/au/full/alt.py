import numpy as np
def power(X,q):
 d,V=np.linalg.eigh(X);return (V*np.maximum(d[:,None,:],1e-15)**q)@V.swapaxes(1,2)
def data(r,d=3,n=4000):
 rng=np.random.default_rng(420)
 def pos():
  a=rng.normal(size=(n,d,d))
  return a@a.swapaxes(1,2)+.01*np.eye(d)
 K,L,P=pos(),pos(),pos()
 def tr(A):return np.trace(A,axis1=1,axis2=2)
 def A(K,P):
  V=power(P,.5)
  return tr(power(P,r)@power(K,r))-tr(power(V@K@V,r))
 def pin(X):return X*np.eye(d)
 gap1=A(K,P)*.5+A(L,P)*.5-A((K+L)/2,P)
 J=np.diag([0.]+[1.]*(d-1));G=np.eye(d)-J
 PP=J@P@J+G@P@G
 gap2=A(K,PP)-A(J@K@J+G@K@G,PP)
 print(r,d,*[(int((x< -1e-6).sum()),round(float(x.min()),7)) for x in [gap1,gap2]],flush=True)
if __name__=="__main__":
 for r in [1.08,1.4,1.8,2.,2.9]:
  for d in [2,3,5]:data(r,d,800)
