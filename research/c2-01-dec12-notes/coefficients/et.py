from gz import *
def et(c,N):
 e=power(c,-1.)
 ij=np.add.outer(np.arange(N),np.arange(N))
 C=np.tril(c[np.subtract.outer(np.arange(N),np.arange(N))])
 E=C@e[ij+1]
 den=np.arange(1,N+1)
 T=np.arange(N)*2+1
 v=np.cumsum(np.sum(abs(E)**2*T,axis=1))/den
 u=np.cumsum(np.sum(abs(E)**2,axis=1))/den
 B=power(c,-2)[ij+2]
 d=C@B@C.T
 m=np.cumsum(np.cumsum(abs(d)**2,axis=1),axis=0)/np.outer(den,den)
 q=np.cumsum(abs(c[:N])**2)/den
 y=m*np.outer(q,q)
 emax=np.linalg.svd(d,compute_uv=False)[0] /N*q[-1]
 return max(v),max(u),y[~np.eye(N,dtype=bool)].max(),y.max(),emax
def test(N,trials):
 rng=np.random.default_rng(10623)
 worst=np.zeros(5)
 for i in range(trials):
  L=rng.integers(2,9)
  xs=np.exp(1j*rng.normal(size=L)*10.**rng.uniform(-2,.75))
  times=np.sort(rng.uniform(0,1,size=L-1))[::-1]
  c=curve(xs,times/np.r_[1.,times[:-1]],2*N)
  sc=et(c,N)
  if (np.array(sc)>np.maximum(worst,1.00001)).any():print(i,np.round(sc,8),flush=True)
  worst=np.maximum(worst,sc)
 print('maxima',worst,flush=True)
if __name__=='__main__':test(14,450)
