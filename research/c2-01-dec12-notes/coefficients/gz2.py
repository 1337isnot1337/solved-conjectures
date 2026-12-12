from sim import *
def D(c,N):
 U=power(c,-2.)
 ij=np.add.outer(np.arange(N),np.arange(N))
 B=U[ij+2]
 C=np.tril(c[np.subtract.outer(np.arange(N),np.arange(N))])
 d=C@B@C.T
 a=np.convolve(c,c)
 Y=C@d@C.T
 assert abs(Y-(np.outer(a[1:N+1],a[1:N+1])-a[ij+2])).max()<1e-4
 n=np.arange(1,N+1)
 R=np.cumsum(np.cumsum(abs(d)**2,axis=1),axis=0)/np.outer(n,n);T=np.cumsum(abs(c[:N])**2)/n;return (R+np.outer(T,T))/2,R * np.outer(T,T)
def screen(N,trials):
 rng=np.random.default_rng(923567)
 worst=np.zeros((2,N,N))
 first=None
 for i in range(trials):
  L=rng.integers(2,9)
  xs=np.exp(1j*rng.normal(size=L)*10.**rng.uniform(-2,.75))
  times=np.sort(rng.uniform(0,1,size=L-1))[::-1]
  c=curve(xs,times/np.r_[1.,times[:-1]],2*N)
  d,y=D(c,N)
  if first is None and d.max()>1.000001:
    first=xs,times
    print('D fails',i,np.unravel_index(d.argmax(),d.shape),d.max(),xs,times,flush=True)
  worst=np.maximum(worst,[d,y])
 print('maxima',worst.max(axis=(1,2)),worst[0,:5,:6],flush=True)
if __name__=='__main__':screen(16,600)
