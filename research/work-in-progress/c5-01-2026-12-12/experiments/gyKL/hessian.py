from test import *
from scipy.optimize import minimize
def coeff(a):
 n=len(a);X,msk,v,h=mk(n);p=np.ones(1)
 for d,m in zip(a,msk):
  p=np.bincount(m.ravel(),(d[:,None]*p[None,:]).ravel())
 return X,p
@lru_cache(None)
def bits(n):
 m=2**n;J=np.arange(m)
 arr=(J[None,:]>>np.arange(n)[:,None])&1
 return arr,(-1.)**(n-arr.sum(0))
def perm(a):
 v,w=bits(len(a))
 return np.prod(a@v,0)@w
def get(X,p,bal=1):
 n=X.shape[1]
 Y=X-1.
 if bal:
  def fun(x):
   t=p*np.exp(Y@x)
   return t.sum(),Y.T@t
  r=minimize(fun,np.zeros(n),jac=True,method='BFGS',options={'gtol':1.e-9})
  p=p*np.exp(Y@r.x)
 d=p.sum();w=p/d
 u=w@X
 G=np.diag(u)+np.outer(u,u)-(X.T*w)@X
 return d,d*d*perm(G),d*d*perm(G/np.outer(u,u)),d*d*perm(G)/u.prod(),G
def chi(a,bal=1):
 X,p=coeff(a);n=len(a)
 G=a.T@a
 N=perm(G)
 h=(1-1/n)**(n-1)
 out=[]
 for i in range(n):
  z=X[:,i]==1;Y=np.delete(X[z],i,1)
  d,q,r,s,H=get(Y,p[z],bal)
  out.append((d/h,q/(h*N),r/(h*N),s/(h*N)))
 return np.array(out)
if __name__=='__main__':
 g=np.random.default_rng(50)
 for n in range(3,9):
  mat=[];best=1
  for _ in range(370):
   a=rds(n,g)
   if np.min(a)<.00001:a=.998*a+.002/n
   p=chi(a);s=chi(a,0)
   mat.append([p[:,1].min(),p[:,1].mean(),p[:,1].max(),s[:,1].mean(),s[:,1].max(),s[:,2].min(),s[:,2].mean(),s[:,2].max()])
   if best>p[:,1].min():best=p[:,1].min();B=a
  print(n,np.round(np.min(mat,0),5),flush=True)
  if best<.9999999:print(np.round(B,4),chi(B)[:,:2],flush=True)
