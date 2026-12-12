from test import *
def hess(a,i=0,j=1,k=0,l=1):
 n=len(a);X,ds,v,h=mk(n);x=np.ones(1)
 b=np.delete(a,[i,j],axis=0)
 d=np.zeros(n);d[k]=1;d[l]=-1
 def mul(q,r,s):
  return np.bincount(ds[s].ravel(),(r[:,None]*q).ravel())
 for t,r in enumerate(b):x=mul(x,r,t)
 y=mul(x,d,-2)
 c=mul(y,d,-1)
 z=mul(y,a[j]-a[i],-1)
 p=mul(mul(x,a[i],-2),a[j],-1)
 N=p@(p/v);M=p[h]/v[h]
 # second derivative of norm minus central, ratio
 s=(z@(z/v)-(p@(z/v))**2/N)
 w=s-2*(p@(c/v))
 return np.array([w/N,w/N+2*c[h]/p[h],w/np.sqrt(N)+2*c[h]/v[h],-(p@(c/v))/N, -c[h]/p[h]])
if __name__=='__main__':
 g=np.random.default_rng(50)
 for n in (3,4,5,6,7,8):
  opt=np.ones(4)*100
  fails=np.zeros(4,dtype=int);examples=[None]*4
  for j in range(1400 if n<8 else 120):
   a=rds(n,g)
   if j%3==1:a[:2]=a[:2].mean(0)
   if j%5==0:a[:,:2]=a[:,:2].mean(1)[:,None]
   w=hess(a)
   for i in range(4):
    if w[i]<opt[i]:examples[i]=a;opt[i]=w[i]
    if w[i]<-1e-9:fails[i]+=1
  print(n,opt,fails,flush=True)
  if opt[0]<-1.e-7:print(np.round(examples[0],3),flush=True)
