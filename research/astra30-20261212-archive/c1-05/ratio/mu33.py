import numpy as np,sys
s0=float(sys.argv[1])
g=lambda a:a-np.mod(a,1)*(1-np.mod(a,1))
a,s=np.meshgrid(np.r_[np.linspace(0,1.8,37),np.arange(1.9,4,.1),np.arange(4,15,.25),np.sqrt(2)-1],np.linspace(s0,1,42))
a=a.ravel();s=s.ravel()
for M in [.002,.02,.05,.1,.13,.15,.171572875254,.2,.25,.35,.5,.75,1,1.5,2,3,4,8,15,25]:
 k=np.arange(1,42)[:,None];t=k/(a+1.e-12)
 ok=np.max((s*k-2)/t**2,axis=0)<=M+1.e-8
 S=(s*k-1+s)/t-t*M
 S=np.maximum(S.max(axis=0),-2*np.sqrt((1-s)*M))
 best=-99
 for mu in [1/3]:
  v=1-mu
  u=np.maximum(1,np.ceil(v*a))/(a+1.e-12)
  B=np.maximum((s*a-u*M)/2,(s*g(v*a)/np.maximum(2*v,1.e-9)-v*M/2))
  lhs=M+mu*S+v*B+s0-a*(s-s0)
  err=np.min(lhs[ok]);id=np.argmin(np.where(ok,lhs,np.inf))
  if err>best:best=err;ans=mu,a[id],s[id]
 print(M,round(best,6),[round(float(z),4) for z in ans],flush=True)
