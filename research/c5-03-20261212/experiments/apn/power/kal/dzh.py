from ra import *
def dz(m):
 d=rd(m);globals().update({k:v for k,v in d.items() if k not in ('m','d')})
 r=np.arange(q)
 k=d['X'];t=r[:,None];bb=r[None,:]
 A0=np.zeros(q,'i8');A0[X[1:]]=Ah[1:];A0[0]=A0[1]=-1
 A1=A0[mul(mul(t,1^bb),iv(t^bb))]
 base=ch(t)*A1
 T1=slice(1,None)
 ix=np.arange(2,q)
 R=mul(r,mul(mul(r,iv(r^1)),mul(r,iv(r^1))))
 def had(X):
  X=X.copy()
  for j in range(m):
   w=X.reshape(q>>(j+1),2,1<<j,-1);u=w[:,0].copy();w[:,0]+=w[:,1];w[:,1]=u-w[:,1]
  return X
 v=psi[mul(r,1<<np.arange(m)[:,None])]<0
 freqs=(v*(1<<np.arange(m)[:,None])).sum(axis=0)
 def evald(M):return had(had(M).T).T[freqs,freqs[R]]*ch(r).conj()
 bd=(t!=bb)&(t>1)&(bb>1)
 V=evald(base*bd)
 V1=evald(base*(t!=bb))
 V2=evald(base*(t!=bb)*(t>1))
 V3=evald(base*np.ones((q,q)))
 print('q',q,'Vs',[cls(U[2:].sum()) for U in [V,V1,V2,V3]])
 assert abs(V[2:].sum()-cv@Ah)<0.1
 for U in [V,V1,V2,V3]:
  x=cls(U)[2:]
  print('gcd',np.gcd.reduce(x.ravel()),np.gcd.reduce((x-x[:1]).ravel()),'norm',round(abs(U[2:]@U[2:].conj())/q**4,5))
 if q==16:print(np.column_stack((r,R,A0,cls(V),cls(V1),cls(V2),cls(V3))))
 return locals()
if __name__=='__main__':
 for m in [2,4,6,8,10]:d=dz(m)
