from richproj import *
import sys
# desired score = A^T y + M^T Q, Q negative semidefinite
def start(mask=W>0):
 global Y,U,B,C,sc
 Y=np.sqrt(D)
 B=sp.diags(Y)@A;C=.07*M
 H=B[:,mask].toarray()
 J=np.flatnonzero(np.any(H!=0,axis=1))
 R,N,S=la.svd(H[J,:],full_matrices=False)
 U0=R[:,N>1.e-8]
 def project(z):
  z=z.copy()
  z[J]-=U0@(U0.T@z[J]);return z
 sc=1/np.sqrt((B.power(2).sum(0)+C.power(2).sum(0)).A1)
 print('project',len(J),len(N),U0.shape,flush=True)
 B=B@sp.diags(sc);C=C@sp.diags(sc)
 rng=np.random.default_rng(333)
 h=rng.normal(size=B.shape[1]);h[mask]=0
 for i in range(30):
  h=B.T@(B@h)+C.T@(C@h);h[mask]=0;beta=np.linalg.norm(h);h/=beta
 return project,beta
def neg(x,eta=0):
 r=[]
 for H,p in zip(blocks(x),P):
  L=p@H@p
  e,v=la.eigh(L,check_finite=False,driver='evd')
  k=sum(e<-eta);f=v[:,:k];s=(f*(e[:k]+eta))@f.T-p*eta
  r.append(s)
 return flat(r)
def grow(tag='d5',delta=.002,niter=3000,y0='inity',Q0='initQ',e=0):
 mask=W>0
 proj,beta=start(mask)
 y=proj(np.load(y0+'.npy')/Y)
 q=neg(np.load(Q0+'.npy')/.07,e)
 target=delta*sc
 target[mask]=0
 yold=y;qold=q;step=1/beta;startime=time()
 for i in range(1,niter+1):
  z=y+(i-1)/(i+2.)*(y-yold)
  b=q+(i-1)/(i+2.)*(q-qold)
  score=B.T@z+C.T@b
  loss=np.maximum(0,target-score)
  loss[mask]=0
  yold=y;qold=q
  y=proj(z+step*(B@loss))
  q=neg(b+step*(C@loss),e)
  if i in [1,10,25,50,100,200,400,700] or i%500==0:
   g=score/sc
   print('i',i,'t',round(time()-startime,1),'loss %.6g gmin %.5g zero %.5g n %d %d need %.4g norm %.4g'%(la.norm(loss),min(g),abs(g[mask]).max(),sum(g< -1e-9),sum(g<delta*.99)-sum(mask),need@g,la.norm(q)),flush=True)
   np.save(tag+'y',Y*y)
   np.save(tag+'Q',.07*q)
   np.save(tag+'g',g);np.save(tag+'x',loss*sc)
   if min(g[~mask])>delta/3:break
if __name__=='__main__': grow()
