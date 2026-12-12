import numpy as np,itertools
from collections import Counter
def polys(f):
 n=len(f);s=np.flatnonzero(f>1e-14);A=f[s];h=(s[:,None]+s[None,:])%n;q=np.fft.fft(f)
 C=np.fft.ifft(q[None,:]*q[(np.arange(n)[None,:]+np.arange(n)[:,None])%n],axis=1)
 M=n*C[:,h]*np.exp(2j*np.pi*np.arange(n)[:,None]*s[None,:]/n)[:,:,None]
 w=f[s]**.5;M*=w[:,None]*w[None,:]
 return block(M,w)
def block(M,w):
 r=w@M@w
 v=M@w-r[:,None]*w
 B=M-r[:,None,None]*np.outer(w,w)-v[:,:,None]*w[None,None,:]-v.conj()[:,None,:]*w[None,:,None]
 def vdot(u,z):return np.einsum('ki,ki->k',u.conj(),z)
 y=(B@v[:,:,None])[:,:,0];z=(B@y[:,:,None])[:,:,0]
 Q=B@B
 s=vdot(v,v);m=vdot(v,y);l=vdot(y,y);p=vdot(y,z);tr5=np.einsum('kij,kji->k',Q@B,Q);tr3=np.einsum('kij,kji->k',Q,B)
 return np.stack([r**5,5*r**3*s,5*r*s*s,5*r**2*m,5*s*m,5*r*l,5*p,tr5,3*r*s,3*m,tr3],axis=1).real
def general(F):
 n,m=F.shape
 w=(F/(n*m))**.5
 M=F.T[None,:, :,None]*F[:,None,None,:]
 M=(M*w[:,:,None,None]*w[None,None,:,:]).reshape(n*m,n*m)
 R=np.zeros((n,n*m));R[np.arange(n),np.arange(n)[:,None]*m+np.arange(m)[None,:]]=w*np.sqrt(n)
 P=R.T@R;Z=np.eye(n*m)-P;X=M@P;Y=M@Z
 return np.array([np.trace(X@X@X@X@X),5*np.trace(X@X@X@X@Y),5*np.trace(X@X@Y@X@Y),5*np.trace(X@X@X@Y@Y),5*np.trace(X@Y@X@Y@Y),5*np.trace(X@X@Y@Y@Y),5*np.trace(X@Y@Y@Y@Y),np.trace(Y@Y@Y@Y@Y),3*np.trace(X@X@Y),3*np.trace(X@Y@Y),np.trace(Y@Y@Y)])
def score(tt):
 return np.r_[tt,tt[2]+tt[3],tt[4]+tt[5],tt[6]+tt[7],tt[1:8].sum(),tt[8:11].sum()]
if __name__=='__main__':
 rng=np.random.default_rng(3723)
 for kind in ['cyc','gen']:
  neg=Counter();least=np.zeros(16);lr=np.ones(8)*1e6
  for i in range(2500):
   n=rng.integers(4,18 if kind=='cyc' else 9)
   if kind=='cyc':
    f=rng.gamma(rng.uniform(.1,2),size=n)
    if i%2:f=(rng.random(n)<rng.uniform(.35,.82)).astype(float)
    if np.count_nonzero(f)<2 or np.all(f==f[0]):continue
    f/=f.sum()
    tt=polys(f).sum(axis=0)
   else:
    f=rng.gamma(rng.uniform(.05,1),size=(n,n));f/=f.sum();f+=1.e-9
    for _ in range(30):f/=f.mean(axis=0);f/=f.mean(axis=1)[:,None]
    if abs(f.mean(axis=0)-1).max()>1e-6:continue
    tt=general(f)
   vv=score(tt)
   if i<4:print(kind,vv.round(6),flush=True)
   for j in np.flatnonzero(vv<-1e-10):
    neg[j]+=1
    if vv[j]<least[j]:
     np.save('neg'+kind+str(j),f);least[j]=vv[j]
   if tt[1]>1e-8:lr=np.minimum(lr,np.r_[tt[2:8],tt[6]+tt[7],tt[1:8].sum()]/tt[1])
  print(kind,neg,least,lr,flush=True)
