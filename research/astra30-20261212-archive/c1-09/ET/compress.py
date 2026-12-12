from richsolver import *
def scale():
 mask=W>0
 proj,beta=start(mask)
 B,C,Y,sc=d.B,d.C,d.Y,d.sc
 H=B[:,mask].T.toarray()
 J=np.flatnonzero(np.any(H!=0,axis=0))
 F=la.pinv(H[:,J],rtol=1.e-9)
 K=C[:,mask].T.tocsr()
 def convert(z,b):
  y=z.copy()
  y[J]-=F@(K@b)
  return y
 def f(z,b):
  return B.T@convert(z,b)+C.T@b
 def tr(v):
  l=B@v
  u=C@v-K.T@(F.T@l[J])
  return proj(l),flat([p@H@p.T for p,H in zip(P,blocks(u))])
 rng=np.random.default_rng(412)
 L=rng.normal(size=B.shape[1]); L[mask]=0
 for i in range(18):
  L=f(*tr(L));L[mask]=0;beta=la.norm(L);L/=beta
 print('reduced',beta,flush=True)
 y,Q=loads('last-p5');q=neg(flat(Q)/.07);r=proj(y/Y)
 g=f(r,q)/sc
 print('unadjusted',np.min(A.T@y+M.T@flat(Q)), 'corrected',np.min(g),np.percentile(g,[.1,1,10,30]),sum(g<-.0001),need@g)
 np.save('bettery',convert(r,q)*Y);np.save('betterQ',q*.07)
if __name__=='__main__':scale()
