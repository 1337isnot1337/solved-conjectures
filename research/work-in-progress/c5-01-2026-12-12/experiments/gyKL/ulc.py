from hessian import *
from math import comb
def qlc(a):
 X,p=coeff(a);n=len(a);v=mk(n)[2]
 q=p*p/v;q/=q.sum()
 ks=X.max()
 Z=np.array([np.bincount(z,q,minlength=n+1) for z in X.T])
 C=np.array([comb(n,k) for k in range(n+1)])
 r=Z/C
 gap=(r[:,1:-1]*r[:,1:-1]-r[:,:-2]*r[:,2:])
 return gap.min(),(gap[:,0]).min(),(gap[:,0]).max(), Z
if __name__=='__main__':
 g=np.random.default_rng(150)
 for n in range(3,9):
  rs=[];worst=1
  for k in range(230):
   a=rds(n,g)
   s,t,u,Z=qlc(a);rs.append([s,t,u])
   if t<worst:worst=t;B=a;U=Z
  print(n,np.min(rs,0),flush=True)
  if worst< -1.e-7:print(np.round(B,3),np.round(U,4),flush=True)
