import numpy as np
k=3-2*np.sqrt(2)
s=np.linspace(k,1,301)
for mu in [.33,.34,.35,.36,.37,.38,.39,.4,.41,.42,.43,.44,.45]:
 best=100
 for a in np.arange((1+mu)/2+1e-6,4,.005):
  v=np.array([np.ceil(a*(1-mu)),a*(1-mu)])[:,None,None]
  u=np.arange(1,7)[None,:,None]
  w=np.arange(2,26)[:,None]
  m=np.max((s*w-2)/w**2,axis=0)
  slack=a-mu*u-(1-mu)*v/2
  bound=a*(mu*(s-(1-s)/u)+(1-mu)/2*s*(1-v%1*(1-v%1)/v)+np.where(slack>=-1e-6,slack*m,-100))
  res=np.max(bound,axis=(0,1))-a*(s-k)+k
  i=res.argmin()
  if res[i]<best:best=res[i];ans=a,s[i]
 print(mu,round(best,6),np.round(ans,4),flush=True)
