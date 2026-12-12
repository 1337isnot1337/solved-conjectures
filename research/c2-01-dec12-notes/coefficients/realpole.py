import numpy as np
from math import factorial as fac
def batch(theta,k,nmax):
 p=theta.shape[1]//2
 z=np.exp(1j*theta)
 s=z[:,None,:]**np.arange(1,nmax+1)[None,:,None]
 M=np.concatenate((s[:,:p,:].real,s[:,:p,:].imag),1)
 b=np.zeros((len(z),2*p,2)); b[:,k-1,0]=1;b[:,p+k-1,1]=1
 v=np.linalg.solve(M,b)
 w=np.einsum('bnt,btd->bnd',s[:,p:,:],v)
 dirs=np.arctan2(-v[:,:,0],v[:,:,1])%np.pi
 Q=np.concatenate((dirs,((np.roll(np.sort(dirs,axis=1),1,axis=1)-np.sort(dirs,axis=1))%np.pi*.001+np.sort(dirs,axis=1))%np.pi),1)
 xx=np.concatenate((w.real[:,:,None,:],w.imag[:,:,None,:]),2)
 uu,dd,tt=np.linalg.svd(xx)
 phi=np.arctan2(tt[:,:,0,1],tt[:,:,0,0])
 cos=np.stack((np.cos(phi),np.sin(phi)),2)
 mask=(np.einsum('btd,bnd->bnt',v,cos)>0).sum(2)==p
 c=np.array([2*k*fac(n+p)/(fac(p-k)*fac(p+k)*fac(n-p-1)*(n*n-k*k))for n in range(p+1,nmax+1)])
 best=np.where(mask,dd[:,:,0],0)/c
 # endpoints, on either side
 for sign in (-1,1):
  e=dirs+sign*1e-10
  x=np.stack((np.cos(e),np.sin(e)),2)
  mask=(np.einsum('btd,bnd->bnt',v,x)>0).sum(2)==p
  raw=np.abs(np.einsum('bnd,btd->bnt',w,x))
  best=np.maximum(best,(raw*mask[:,None,:]).max(-1)/c)
 return best
if __name__=="__main__":
 rng=np.random.default_rng(0)
 for p in (2,3,4,5):
  angles=rng.uniform(-np.pi,np.pi,(1000,2*p))
  for k in range(1,p+1):
   a=batch(angles,k,p+3);print(p,k,a.max(0),flush=True)
