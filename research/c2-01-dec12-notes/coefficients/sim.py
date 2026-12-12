import numpy as np
from math import comb
def kstep(s,x,N):
 w=np.zeros(N+1)
 w[1]=s
 for i in range(2,N+1):
  w[i]=2*(1-s)*w[i-1]-w[i-2]+s*np.dot(w[:i],w[i-1::-1])
 a=np.cumsum(np.r_[1,-w[1:]])
 z=np.power(x,np.arange(N+1))
 m=np.zeros((N+1,N+1),complex)
 for j in range(N+1):
  m[j:,j]=z[:N+1-j]*a[j:]
  a=np.convolve(w,a)[:N+1]
 return m
def curve(xs,ss,N):
 c=xs[-1]**np.arange(N+1)
 for s,x in zip(ss[::-1],xs[-2::-1]):
  c=kstep(s,x,N)@c
 return c
def power(c,a):
 n=len(c)
 y=np.zeros_like(c)
 y[0]=1.
 for j in range(1,n):
  y[j]=np.dot(((a+1)*np.arange(1,j+1)-j)*c[1:j+1],y[j-1::-1])/j
 return y
def calc(c,p,a):
 n=len(c)
 f=np.r_[0,np.convolve(c,c)[:n-1]]
 if a==0.:
  inv=power(c,-1)
  h=np.convolve(c[1:]*np.arange(1,n),inv)[:n-1]
  r=np.r_[0.,2*h/np.arange(1,n)]
  h=f
 else:
  h=power(c,2*a)
  r=h.copy()
  r[0]=0.
  h=np.convolve(h,f)[:n]
 res=[r.copy()]
 for j in range(1,p):
  r=r[j]*h-r
  r[:j+1]=0.
  res.append(r.copy())
  h=np.convolve(h,f)[:n]
 return np.array(res)
def score(c,p,alpha,k):
 r=calc(c,p,alpha)
 x=np.abs(r)/np.where(k>0,k,1.)
 y=np.cumsum(x*x*k,axis=1)/np.maximum(1.e-30,np.cumsum(k,axis=1))
 l=np.cumsum(np.cumsum(x*x*k,axis=1),axis=1)/np.maximum(1.e-30,np.cumsum(np.cumsum(k,axis=1),axis=1))
 return np.array([x,y,l]).max(axis=2)
def sample(N=28,p=9,B=750):
 rng=np.random.default_rng(7651358)
 alphas=[0.,0.5,1.]
 K={a:calc(np.ones(N+1),p,a) for a in alphas}
 m={a:np.zeros((3,p)) for a in alphas}
 for i in range(B):
  L=rng.integers(2,10)
  xs=np.exp(1j*rng.normal(size=L)*10.**rng.uniform(-1.,.35))
  t=np.sort(rng.uniform(0,1,size=L-1))[::-1]
  ss=t/np.r_[1.,t[:-1]]
  c=curve(xs,ss,N)
  for a in alphas:
   m[a]=np.maximum(m[a],score(c,p,a,K[a]))
 for a in alphas:
  print(a,m[a].round(8))
if __name__=='__main__':sample()
