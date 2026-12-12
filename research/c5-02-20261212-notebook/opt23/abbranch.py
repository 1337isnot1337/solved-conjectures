from phase3 import *
def bnb(q,lo,hi,layer=1,alpha=1.,thr=-1.,limit=300,verbose=False):
 u,g,f,B,b=setup(q,lo,hi,layer)
 # minimize alpha*p - kappa
 c=alpha*u-g
 k=len(g)
 a=np.arange(q)
 t=np.minimum(a,q-a)
 H=np.minimum((a[None,:]+a[:k,None])%q,(-a[None,:]-a[:k,None])%q)
 V=[np.unique(np.sort(np.stack([v,t]).T),axis=0) for v in H]
 R=[np.eye(k)[v].sum(1) for v in V]
 # additional cuts from phase dilation all
 z=((a[:k,None]*a[None,:k])%q)/q
 S=-(1.-2.*np.minimum(z,1.-z))*u
 B=np.vstack([B,S[2:]]);b=np.r_[b,[-.08]*(k-2)]
 best=10;sol=None;count=0
 def dfs(C,d,s,depth):
  nonlocal count,best,sol
  count+=1
  if count>=limit:return
  z=linprog(c,A_ub=C,b_ub=d,bounds=list(zip(np.zeros(k),s)),method='highs-ds',options={'threads':1})
  if not z.success or z.fun>=best:return
  y=z.x
  if z.fun>=-thr:
   best=z.fun;sol=y
   return
  v=np.maximum(0.,np.max(y[H]+y[t]-1,axis=1))
  x=v*y
  if x.max()<=1e-10:
   best=z.fun;sol=y
   return
  i=x.argmax()
  w=s.copy();w[i]=0
  if verbose:print(' '*depth,i,round(z.fun,5))
  dfs(C,d,w,depth+1)
  dfs(np.vstack([C,R[i]]),np.r_[d,np.ones(len(R[i]))],s,depth+1)
 dfs(B,b,np.ones(k),0)
 if sol is None:return q,0,0,10,count
 return q,u@sol,g@sol,best,count
if __name__=='__main__':
 for i in range(2,102):
  a=bnb(i,.2486,.32,2,1.,-.133,80)
  print('%d %.6f %.6f %.6f %d'%a,flush=True)
