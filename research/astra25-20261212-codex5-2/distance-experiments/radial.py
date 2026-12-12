from trees import *
def lscenter(z):
 w=z-z.mean();s=abs(w)**2
 x,y=np.linalg.lstsq(2*np.c_[w.real,w.imag],s-s.mean(),rcond=None)[0]
 return (x+1j*y)+z.mean()
def bound(z,c,extra=False):
 n=len(z);D=(abs(z[:,None]-z[None,:])**2)+np.eye(n);z=z-c
 y=abs(z)**2; b=y.mean();u=y-b;s=y[:,None]+y[None,:]
 a=(y[:,None]-y[None,:])**2/D;E=a.sum()/2
 L=(a*(1-s)).sum()/2-(n-1)*(u@u)
 B=2*L+E**2/(n*(n-1)/2)
 if b>.5:return -1e20
 return B if not extra else (B,E,np.round(y,4),np.round(b,4))
def examine(s,x):
 C,o,v=mat(s);z=v@np.exp(1j*np.r_[0,x]);z-=z.mean()
 p=bound(z,lscenter(z),True)
 return p,bound(z,0)
def cases():
 for n in range(4,11):
  for s in words(n):
   C,o,v=mat(s);r=root(C,np.arange(1,n-1)*pi/n)
   if not r:continue
   x,h,l,d=r
   if max(d)>1.000001 or min(l)<-1e-6:continue
   print(''.join('+' if w==1 else '-' for w in s),examine(s,x),flush=True)
def sample(n):
 count=Counter();bad=None;best=-1e10
 for i in range(1500):
  k=n-2;s=np.random.choice([-1,1],size=k);t=np.random.uniform(.5,1.5,k)
  x=np.cumsum(t*np.random.uniform(1.5,pi)/sum(t))
  C,o,v=mat(s);z=v@np.exp(1j*np.r_[0,x]);d=abs(C@np.exp(1j*np.r_[0,x]));z-=z.mean()
  if max(d)>1.000001:continue
  r=bound(z,lscenter(z));rc=bound(z,0)
  u=np.sum(2*np.log(2*d))-n*np.log(n)
  count[int(r>0),int(rc>0)]+=1
  if max(r,rc)<0 and u>best:bad=(s,z,x,u,r,rc);best=u
 print(n,count,'best negative objective',best,flush=True)
 if bad is not None:np.savez('badcase%d'%n,s=bad[0],z=bad[1],x=bad[2],u=bad[3])
if __name__=='__main__':
 cases();np.random.seed(973)
 for n in [5,6,8,10,15,20]:sample(n)
