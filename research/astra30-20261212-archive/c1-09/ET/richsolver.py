from dualrich import *
import dualrich as d
def grow2(tag='richc',delta=.002,niter=5200,y0='inity',Q0='initQ',e=0):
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
  return proj(l),C@v-K.T@(F.T@l[J])
 rng=np.random.default_rng(412)
 L=rng.normal(size=B.shape[1]); L[mask]=0
 for i in range(40):
  L=f(*tr(L));L[mask]=0;beta=la.norm(L);L/=beta
 print('beta',beta,'old',flush=True)
 y=proj(np.load(y0+'.npy')/Y)
 q=neg(np.load(Q0+'.npy')/.07,e)
 target=delta*sc
 target[mask]=0
 yold=y;qold=q;step=1.02/beta;startime=time()
 for i in range(1,niter+1):
  z=y+(i-1)/(i+2.)*(y-yold)
  b=q+(i-1)/(i+2.)*(q-qold)
  score=f(z,b)
  loss=np.maximum(0,target-score)
  loss[mask]=0
  yold=y;qold=q
  r,s=tr(loss)
  y=proj(z+step*r)
  q=neg(b+step*s,e)
  if i in [1,10,25,50,100,200,400,700,niter] or i%500==0:
   g=f(y,q)/sc
   print('i',i,'t',round(time()-startime,1),'loss %.6g gmin %.5g zero %.5g n %d %d need %.4g norm %.4g'%(la.norm(loss),min(g[~mask]),abs(g[mask]).max(),sum(g< -1e-9),sum(g<delta*.99)-sum(mask),need@g,la.norm(q)),flush=True)
   np.save(tag+'y',Y*convert(y,q))
   np.save(tag+'Q',.07*q)
   np.save(tag+'g',g);np.save(tag+'x',loss*sc)
   if min(g[~mask])>delta/3:break
if __name__=='__main__':grow2(niter=4800)
