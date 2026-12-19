import numpy as np,sys
def traces(f,groups=None,reduce=False):
 n=len(f);s=np.flatnonzero(f>0);A=f[s];h=s[:,None]+s[None,:]
 if groups is None:
  q=np.fft.fft(f)
  C=np.fft.ifft(q[None,:]*q[(np.arange(n)[None,:]+np.arange(n)[:,None])%n],axis=1)
  M=C[:,h%n]*np.exp(2j*np.pi*np.arange(n)[:,None]*s[None,:]/n)[:,:,None]
 else:
  mul,chi=groups;C=(f[None,:]*chi)@f[mul]
  M=C[:,mul[np.ix_(s,s)]]*chi[:,s,None]
 w=f[s]**.5;M*=w[:,None]*w[None,:]*n
 h=n*(C[0,h%n] if groups is None else C[0,mul[np.ix_(s,s)]]).real
 if reduce: M/=h
 B=M@M;L=B@M
 return np.einsum('ijk,ikj->i',B,L).real
def score(f):
 n=len(f)
 t=traces(f);u=traces(f,reduce=True)
 return [t.sum()/t[0],u.sum(),t.sum(),t.min(),t[0]]
def screen(maxn):
 rng=np.random.default_rng(153)
 for n in range(4,maxn+1):
  S=np.arange(n);Q=1e5;P=1e5
  for i in range(950 if n<27 else 280):
   if i<200:f=(rng.random(n)<rng.uniform(.15,.95)).astype(float)
   elif i<460:f=rng.gamma(rng.uniform(.1,10),size=n)
   else:f=np.maximum(0,rng.random(n)*2-rng.uniform(.2,1.6))
   if np.count_nonzero(f)<2 or np.all(f==f[0]):continue
   f/=f.sum();v=score(f)
   if v[0]<Q:Q=v[0];q=f.copy()
   if v[1]<P:P=v[1];p=f.copy()
  print(n,'raw',Q,'norm',P,flush=True)
  if Q<1-1e-8:print('Counter raw',q.tolist(),score(q),flush=True)
  if P<1-1e-8:print('Counter norm',p.tolist(),score(p),flush=True)
if __name__=='__main__':
 print(score(np.array([1,1,1,1,0,0])/4),flush=True);screen(int(sys.argv[1]))
