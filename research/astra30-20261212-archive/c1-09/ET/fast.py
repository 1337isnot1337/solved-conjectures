from richsolver import *
import os
def solve(tag='fast',delta=.001,niter=3500,y0='richcy',Q0='richcQ',e=0):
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
 y=proj(np.load(y0+'.npy')/Y)
 q=neg(np.load(Q0+'.npy')/.07,e)
 target=delta*sc
 target[mask]=0
 yold=y;qold=q;step=1/12;startime=time()
 mom=0;cnt=0
 for i in range(1,niter+1):
  mom+=1
  z=y+(mom-1)/(mom+2.)*(y-yold)
  b=q+(mom-1)/(mom+2.)*(q-qold)
  score=f(z,b)
  loss=np.maximum(0,target-score)
  loss[mask]=0
  yold=y;qold=q
  r,s=tr(loss)
  step=min(step*1.09,4.)
  while True:
   y=proj(z+step*r)
   q=neg(b+step*s,e)
   gy=y-z;gq=q-b
   dist=gy@gy+gq@gq
   v=f(y,q)
   after=np.maximum(0,target-v);after[mask]=0
   diff=after@after-loss@loss+2*(loss@(v-score))
   if diff*step<dist*1.1+1.e-21:break
   step*=max(.25,min(.6,dist/(step*diff)))
  if gy@(y-yold)+gq@(q-qold)<0:mom=0;cnt+=1
  if i in [1,10,25,50,100,200,400,700,niter] or i%500==0:
   g=v/sc
   print('i',i,'t',round(time()-startime,1),'loss %.5g min %.5g zero %.3g n %d %d need %.3g norm %.3g step %.4g cnt %d'%(la.norm(after),min(g[~mask]),abs(g[mask]).max(),sum(g< -1e-9),sum(g<delta*.99)-sum(mask),need@g,la.norm(q),step,cnt),flush=True)
   np.save(tag+'y',Y*convert(y,q))
   np.save(tag+'Q',.07*q)
   np.save(tag+'g',g);np.save(tag+'x',after*sc)
   if min(g[~mask])>delta*.65:break
if __name__=='__main__':solve()
