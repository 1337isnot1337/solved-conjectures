import os,time,sys,numpy as np
from gridD import *
import scipy.linalg as la
class Test:
 def __init__(self,p,n,kinds):
  self.p=p
  self.n=n
  self.kinds=kinds
  A,ev=matD(n)
  F=np.vstack([assemble(p),out[False,()]*(1-p)/(1-2*p)])
  self.F=F
  self.A=A
  self.cap=((p/2-m)*out[False,()]/(1-2*p)-(p*p*out[False,()]/(1-2*p)-out[False,(0,)]/2))/p
  U,d,T=la.svd(A[:-1],full_matrices=False)
  U=(U[:,d>1e-8].T/d[d>1e-8,None])
  self.U=la.block_diag(U,[[1.]])
  self.V=(self.U@A).T.copy()
  self.H=self.U@F
  self.C=np.stack([ev(k) for k in kinds])
  self.H=self.H
  self.cap=self.cap
  self.pool=np.arange(0,A.shape[1],max(1,A.shape[1]//1100))
  self.pool=np.unique(np.r_[self.pool,A.shape[1]-n+np.arange(n)])
  self.dual=0
 def best(self,x):
  # min over moment measures of maxscore. dual max w*M s.t. wA <= mix*C
  f=self.H@x
  cap=self.cap@x
  d=len(f)
  wc=len(self.kinds)
  cost=np.r_[-f,np.zeros(wc)]
  mat=np.hstack([self.V,-self.C.T])
  for it in range(150):
   r=self.pool
   a=linprog(cost,A_ub=mat[r],b_ub=np.zeros(len(r)), A_eq=np.r_[np.zeros(d),np.ones(wc)][None,:],b_eq=[1.],bounds=[(-50.,50.)]*(d-1)+[(-50.,0.)]+[(0,1)]*wc,method='highs-ds',options={'threads':1,'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
   if not a.success:
    print('error',a.message,flush=True);return []
   res=mat@a.x
   U=a.x[:d]@self.U
   score=U@self.F-self.cap
   v=score@x
   if v < 1e-8:break
   if res.max()<3e-8:break
   k=np.argsort(-res)
   self.pool=np.unique(np.r_[self.pool,k[:min(200,(res>1e-9).sum())]])
  print('adj gain',v,'cap',cap,'rows',len(self.pool),it,'res',res.max(),'cuts',a.x[d:].round(3),flush=True)
  if v>1.e-8:
   # strip null space
   return [-score]
  return []
def kinds():
 z=[.05,.10,.14,.17,.20,.24,.30,.40,.50,1.]
 for a in [.3,.55,-.2]:
  for b in [.12,.23]:
   z.append(lambda s,d,a=a,b=b:np.clip(d/np.maximum(.02,b+a*(.65-s)),-1.,1.))
 return z
if __name__=='__main__':
 x=np.load('wide29.npy')[-410:]
 for n in (15,20,25,30,36):
  t=time.process_time()
  h=Test(.29,n,kinds())
  h.best(x)
  print('time',time.process_time()-t,flush=True)
