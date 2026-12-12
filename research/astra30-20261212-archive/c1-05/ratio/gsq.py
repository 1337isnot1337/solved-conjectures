import numpy as np
V=np.load('v0.npy')
def req(X,la=.06):
 h=X[:,1:5]
 p=X[:,5:].reshape(-1,2,2)
 a=np.c_[p.sum(axis=2),p.sum(axis=1)]-h
 r=1/7+la*(4/7-a)
 k=.5*(np.sqrt(r[:,:2,None])+np.sqrt(r[:,None,2:]))**2
 G=(p-k)/np.maximum(p,2*p-.5858)
 H=np.maximum(0,G)
 T=(H**2).sum(axis=(1,2))
 d=H[:,0,0]*H[:,1,1]-H[:,0,1]*H[:,1,0]
 norm=(.5*(T+np.sqrt(np.maximum(0,T*T-4*d*d))))**.5
 return G,norm,a
if __name__=='__main__':
 rng=np.random.default_rng(123)
 mats=[V]
 for k in [2,3,6]:
  m=rng.integers(len(V),size=(40000,k))
  w=rng.exponential(size=(len(m),k))**2
  x=np.einsum('ijk,ij->ik',V[m],w/w.sum(axis=1)[:,None])
  mats.append(x)
 X=np.vstack(mats)
 for la in [.046,.052,.056,.061,.065,.07,.08,.09,.10]:
  G,n,a=req(X,la)
  print(la,end=' ')
  for thr in [4,3.92,3.8,3.6,3.4,3.2,3.,2.8,2.6,2.4]:
   mask=X[:,5:].sum(axis=1)<=thr+1e-8
   print(round(n[mask].max(),6),end=' ')
  print(flush=True)
  if la in [.061,.08]:
   for k in [4.,3.8,3.6,3.4,3.2,3.,2.8,2.6,2.4]:
    m=X[:,5:].sum(axis=1)<=k+1e-8
    i=np.argmax(n*m);print(k,round(n[i],5),X[i,1:].round(3),G[i].ravel().round(3),a[i].round(3))
