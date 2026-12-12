import numpy as np
def evals(f,red=True):
 n=len(f);s=np.flatnonzero(f>0);A=f[s];h=(s[:,None]+s[None,:])%n;q=np.fft.fft(f)
 C=np.fft.ifft(q[None,:]*q[(np.arange(n)[None,:]+np.arange(n)[:,None])%n],axis=1)
 M=n*C[:,h]*np.exp(2j*np.pi*np.arange(n)[:,None]*s[None,:]/n)[:,:,None]
 if red:M/=n*C[0,h].real
 w=f[s]**.5;M*=w[:,None]*w[None,:]
 r=np.einsum('kij,i,j->k',M,w,w).real
 l=np.linalg.eigvalsh(M)
 return np.array([[np.sum(l[1:]**a),np.sum(r[1:]**a),np.sum(np.maximum(-l,0)**a),np.sum(l**a),np.sum(l[0]**a)] for a in [3,5,7]]),l,r
if __name__=='__main__':
 g=np.array([1,1,1,1,0,0])/4
 for red in [True,False]:
  z,l,r=evals(g,red);print(z,l,r,flush=True)
 rng=np.random.default_rng(155)
 for n in range(3,23):
  z=np.full((2,3),np.inf)
  for i in range(160):
   if i<100:f=(rng.random(n)<rng.uniform(.15,.94)).astype(float)
   else:f=rng.gamma(1.6,size=n)
   if np.count_nonzero(f)<2 or np.all(f==f[0]):continue
   f/=f.sum()
   for red in [True,False]:
    r,l,v=evals(f,red)
    z[int(red)]=np.minimum(z[int(red)],r[:,0]/np.maximum(r[:,1],1e-33))
    if np.any((r[:,0]-r[:,1])<-1e-6) and r[1,0]<r[1,1]-1e-6:print('fail',n,red,f,r,flush=True);exit()
  print(n,z.flatten().round(6),flush=True)
